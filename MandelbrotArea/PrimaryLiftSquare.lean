module

public import MandelbrotArea.PrimaryLiftMarked
import MandelbrotArea.WindowTransferLiftPaths
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.NormNum

/-!
# A square lift with fixed endpoint values

Restrict the second coordinate to the open set where the initial
root is nonzero. This keeps every noncritical endpoint in the covering
problem. On the other rows the root is zero, and continuity follows
from the norm of its square.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {γ : C(I,ℂ)}

/-- Lift a homotopy through squaring when its zero set stays fixed. -/
private theorem fixed_zero_lift {A : Type} [TopologicalSpace A]
    (F : I × A → ℂ) (t : Continuous F) (g : C(A,ℂ))
    (s : ∀ u, F (0,u) = g u ^ 2)
    (k : ∀ z : I × A, F z = 0 ↔ g z.2 = 0) :
    ∃ H : I × A → ℂ, Continuous H ∧ (∀ z, H z ^ 2 = F z) ∧ ∀ u, H (0,u) = g u := by
  let D := {u : A | g u ≠ 0}
  let B : Set (I × A) := Prod.snd ⁻¹' D
  have op : IsOpen B := (isOpen_ne_fun g.continuous continuous_const).preimage continuous_snd
  let cov := isCoveringMap_npow 2 (𝕜:=ℂ) (by norm_num)
  have ne (z : I × D) : F (z.1,z.2) ≠ 0 := fun e ↦ z.2.property ((k _).mp e)
  let f : C(I × D,{z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨F (z.1,z.2),ne z⟩,
      (t.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let a : C(D,{z : ℂ // z ≠ 0}) :=
    ⟨fun u ↦ ⟨g u,u.property⟩,(g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have base (u : D) : f (0,u) = (⟨(a u).val^2,pow_ne_zero 2 (a u).property⟩ :
      {z : ℂ // z ≠ 0}) := Subtype.ext (s u)
  let L := cov.liftHomotopy f a base
  let H (z : I × A) := if b : z.2 ∈ D then (L (z.1,⟨z.2,b⟩)).val else 0
  have onD (z : I × A) (b : z.2 ∈ D) : H z = (L (z.1,⟨z.2,b⟩)).val := dite_eq_left b
  have sq (z : I × A) : H z ^ 2 = F z := by
    by_cases b : z.2 ∈ D
    · rw [onD z b]
      exact congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts f a base) (z.1,⟨z.2,b⟩))
    · rw [show H z = 0 from dite_eq_right b,(k z).mpr (not_not.mp b)]
      simp
  have regular : ContinuousOn H B := by
    let w (z : B) : I × D := (z.val.1,⟨z.val.2,z.property⟩)
    have cw : Continuous w :=
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (L.continuous.comp cw)).congr
      (fun z ↦ (onD z.val z.property).symm)
  refine ⟨H,continuous_iff_continuousAt.mpr ?_,sq,?_⟩
  · intro z
    by_cases b : z ∈ B
    · exact regular.continuousAt (op.mem_nhds b)
    have zero : H z = 0 := dite_eq_right b
    have zero' : F z = 0 := by rw [← sq,zero]; simp
    rw [ContinuousAt,zero]
    refine Metric.tendsto_nhds.mpr fun ε p ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (t.tendsto z) (ε^2) (sq_pos_of_pos p)] with y hy
    rw [zero',dist_zero_right,← sq,norm_pow] at hy
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 p.le hy
  · intro u
    by_cases b : u ∈ D
    · rw [onD (0,u) b]
      exact congrArg Subtype.val (cov.liftHomotopy_zero f a base ⟨u,b⟩)
    exact (show H (0,u) = 0 from dite_eq_right b).trans (not_not.mp b).symm

/-- A continuous square root of a constant is fixed by its starting value. -/
private lemma root_fixed {b : ℂ} {h : I → ℂ} (p : Continuous h) (l : h 0 = b)
    (k : ∀ u, h u ^ 2 = b ^ 2) (u : I) : h u = b := by
  by_cases z : b = 0
  · simpa [z] using k u
  have ne (v : I) : h v ≠ 0 := fun e ↦ (pow_ne_zero 2 z) ((k v).symm.trans (by simp [e]))
  exact (Carry.square_constant p ne (fun v w ↦ (k v).trans (k w).symm) u 0).trans l

/-- A marked homotopy lifts from the given initial path through squaring,
also when one or both endpoints lie over the critical value. -/
public theorem boundary_lift (F : I × I → ℂ) (t : Continuous F)
    (s : ∀ u, F (0,u) = γ u ^ 2)
    (i : ∀ u, F (u,0) = γ 0 ^ 2) (j : ∀ u, F (u,1) = γ 1 ^ 2)
    (q : ∀ z : I × I, z.2 ≠ 0 → z.2 ≠ 1 → F z ≠ 0) :
    ∃ H : I × I → ℂ, Continuous H ∧ (∀ z, H z ^ 2 = F z) ∧
      (∀ u, H (0,u) = γ u) ∧ (∀ u, H (u,0) = γ 0) ∧ (∀ u, H (u,1) = γ 1) := by
  have fixed (z : I × I) : F z = 0 ↔ γ z.2 = 0 := by
    obtain ⟨u,v⟩ := z
    by_cases a : v = 0
    · simp [a,i]
    by_cases b : v = 1
    · simp [b,j]
    have ne : γ v ≠ 0 := fun e ↦ q (0,v) a b (by simp [s,e])
    exact iff_of_false (q (u,v) a b) ne
  obtain ⟨H,c,k,l⟩ := fixed_zero_lift F t γ s fixed
  have edge (v : I) (h : ∀ u, F (u,v) = γ v ^ 2) (u : I) : H (u,v) = γ v :=
    root_fixed (h:=fun w ↦ H (w,v)) (c.comp (continuous_id'.prodMk continuous_const))
      (l v) (fun w ↦ (k (w,v)).trans (h w)) u
  exact ⟨H,c,k,l,edge 0 i,edge 1 j⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
