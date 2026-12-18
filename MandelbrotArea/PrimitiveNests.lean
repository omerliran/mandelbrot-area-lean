module

public import MandelbrotArea.LittleFilled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Every limiting parameter in these nests is infinitely renormalizable

The periods in the statement are periods of restrictions of the
original quadratic polynomial. They are not labels attached to a
formal sequence. The block lengths are arbitrary and need not be bounded.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Nest

variable {T : Nest} {c : ℂ} (hc : c ∈ T.set)
include hc

public theorem restriction (j : ℕ) (p : 1 < (T.W j).q) :
    ∃ V : Set ℂ, Primitive c (T.W j).q (T.W j).domain V ∧
      filled ((quad c)^[(T.W j).q]) (T.W j).domain = (T.W j).little c := by
  obtain ⟨s,rfl,hs⟩ := normalized hc j
  have t : ‖s‖ ≤ 3 := by linarith
  have f := (T.good j).filled_eq t
  refine ⟨(T.W j).target s,?_,f⟩
  refine ⟨p,(T.good j).quadraticLike t,?_,?_,?_,?_⟩
  · rw [f]; exact stays hc _
  · rw [f]; exact (T.good j).little_compact t
  · rw [f]; exact (T.good j).little_connected t (stays hc j)
  · rw [f]; exact fun _ _ ↦ (T.good j).disjoint (box_mem hc j)

public theorem primitive : PrimitiveInfinite c := by
  have p (j : ℕ) : 1 < (T.W (j+1)).q :=
    lt_of_le_of_lt (T.W j).qp (T.increasing (Nat.lt_succ_self j))
  choose V k using fun j ↦ restriction hc (j+1) (p j)
  refine ⟨fun j ↦ (T.W (j+1)).q,fun j ↦ (T.W (j+1)).domain,V,
    (fun i j h ↦ T.increasing (Nat.succ_lt_succ h)),fun j ↦ T.divides (Nat.le_succ _),
    fun j ↦ (k j).1,fun j ↦ ?_⟩
  rw [(k (j+1)).2,(k j).2]
  exact little_nested hc (j+1)

public theorem uniform_area (j : ℕ) :
    dist c (T.W j).a ^ 2 * π ≤ 40*volume.real (T.good j).component.val :=
  (T.good j).area_bound (box_mem hc j)

end Nest

/-- Realization by a sequence of returns in the prescribed windows. -/
@[expose] public def Realizes (b : ℕ → ℕ) (c : ℂ) :=
  ∃ T : Nest, T.W 0 = Window.unit ∧ (∀ j, (T.move j).m = b j) ∧ c ∈ T.set

public theorem realizes_exists {b : ℕ → ℕ} (l : ∀ j, 64 ≤ b j) : ∃ c : ℂ, Realizes b c := by
  obtain ⟨T,w,k⟩ := Nest.build Window.unit_good l
  obtain ⟨c,hc⟩ := T.nonempty
  exact ⟨c,T,w,k,hc⟩

public theorem Realizes.properties {b : ℕ → ℕ} {c : ℂ} (h : Realizes b c) :
    c ∈ exceptional ∧ PrimitiveInfinite c ∧ Ample c := by
  obtain ⟨T,_,_,hc⟩ := h
  exact ⟨Nest.exceptional_mem hc,Nest.primitive hc,Nest.ample hc⟩

public theorem primitive_ample_exists : ∃ c : ℂ, c ∈ exceptional ∧ PrimitiveInfinite c ∧ Ample c := by
  obtain ⟨c,h⟩ := realizes_exists (b := fun _ ↦ 64) fun _ ↦ le_rfl
  exact ⟨c,h.properties⟩

public theorem realizes_null : volume {c : ℂ | ∃ b, Realizes b c} = 0 := by
  refine measure_mono_null ?_ Nest.null
  rintro c ⟨_,T,_,_,h⟩
  exact ⟨T,h⟩

end
end MandelbrotArea.Periods.Renorm
