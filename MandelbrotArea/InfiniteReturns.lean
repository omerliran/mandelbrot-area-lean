module

public import MandelbrotArea.GeneralFilled
public import MandelbrotArea.PrimitiveNests
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Infinitely many genuine quadratic-like returns exclude attraction

Only the existence of restrictions with unbounded periods and a
nonescaping critical point is used. This includes the primitive and
satellite cases without any assumption on the intersections between
the images of the filled set. It is used as an outer class, without
claiming equivalence to any definition of infinite renormalizability.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


/-- A return of period n+1. Compactness and connectedness are consequences. -/
@[expose] public def HasReturn (c : ℂ) (n : ℕ) :=
  ∃ U V, QuadraticLike ((quad c)^[n+1]) U V ∧ 0 ∈ filled ((quad c)^[n+1]) U

@[expose] public def InfiniteReturns (c : ℂ) := ∃ᶠ n : ℕ in atTop, HasReturn c n

variable {c : ℂ} {n : ℕ}

public theorem PrimitiveInfinite.infinite (h : PrimitiveInfinite c) : InfiniteReturns c := by
  obtain ⟨q,U,V,i,_,p,_⟩ := h
  apply frequently_atTop.mpr
  intro k
  obtain ⟨j,hj⟩ := (i.tendsto_atTop.eventually (eventually_gt_atTop k)).exists
  refine ⟨q j-1,by omega,U j,V j,?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ q j by omega)]
  exact ⟨(p j).restriction,(p j).critical⟩

public lemma HasReturn.mem (h : HasReturn c n) : c ∈ M := by
  obtain ⟨U,V,l,j⟩ := h
  obtain ⟨B,b⟩ := orbit_bound (c := c) (Nat.succ_pos n) l.relatively_compact
  exact ⟨B,b 0 (fun i ↦ subset_closure (j i))⟩

public lemma HasReturn.nonzero (h : HasReturn c n) : dyn c n ≠ 0 := by
  obtain ⟨U,V,l,_⟩ := h
  obtain ⟨φ,ψ,b⟩ := l.charts
  exact b.nonzero

public lemma HasReturn.bound (h : HasReturn c n) {R : ℝ} (r : 0 < R) (l : 0 < n)
    (s : ∀ z ∈ ball (critical n c) R, StablePhase c z) :
    R ≤ 4*‖c‖*‖dyn c n‖ := by
  obtain ⟨U,V,k,a⟩ := h
  obtain ⟨φ,ψ,b⟩ := k.charts
  exact b.stable_radius l r a k.compact (subset_closure.trans k.inside) s

namespace InfiniteReturns
variable (h : InfiniteReturns c)
include h

public theorem exceptional_mem : c ∈ exceptional := by
  have w : ∃ᶠ n : ℕ in atTop, HasReturn c n := h
  refine ⟨w.exists.choose_spec.mem,fun a ↦ ?_⟩
  obtain ⟨m,b⟩ := mem_iUnion.mp a
  obtain ⟨p,x⟩ := mem_test.mp b
  obtain ⟨R,r,s⟩ := uniform_stable x
  have k := (attracts_decay x).const_mul (4*‖c‖)
  rw [mul_zero] at k
  obtain ⟨n,d,l,t,f⟩ := (w.and_eventually ((eventually_gt_atTop 0).and
    (s.and (k.eventually (gt_mem_nhds r))))).exists
  exact (d.bound r l t).not_gt f

public lemma nonzero (i : ℕ) : dyn c i ≠ 0 := by
  have w : ∃ᶠ n : ℕ in atTop, HasReturn c n := h
  obtain ⟨n,b,d⟩ := frequently_atTop.mp w i
  exact Return.dyn_before d.nonzero b

public lemma no_center (i : ℕ) : critical i c ≠ 0 := by
  intro e
  have u := h.nonzero (i+1)
  rw [dyn_succ,e,mul_zero,zero_mul] at u
  exact u rfl

end InfiniteReturns

public theorem PrimitiveInfinite.exceptional_mem (h : PrimitiveInfinite c) : c ∈ exceptional :=
  h.infinite.exceptional_mem

end
end MandelbrotArea.Periods.Renorm
