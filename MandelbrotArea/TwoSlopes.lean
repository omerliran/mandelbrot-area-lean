module

public import MandelbrotArea.OptimalSlope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The unweighted sum and the full area from one real function

Two disjoint translates of the same construction give both endpoint
values, including an exact reformulation of the exceptional-area
problem as an equality of two derivatives.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

open Periods

@[expose] public def pair (p q : ℝ → ℝ) (x : ℝ) := lift p x + lift q (x-3)

variable {p q : ℝ → ℝ} {S T : ℝ}

public lemma Tangent.outside (h : Tangent S p) {x : ℝ} (a : 1 < |x|) :
    HasDerivAt (lift p) 0 x := by
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds a)] with t ht
  exact h.2.2.2.1 t ht.le

public lemma Tangent.joint (h : Tangent S p) (v : Tangent T q) :
    ContDiff ℝ 1 (pair p q) ∧ deriv (pair p q) 0 = S ∧ deriv (pair p q) 3 = T := by
  have t (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x-3) 1 x := (hasDerivAt_id' x).sub_const _
  refine ⟨h.2.1.add (v.2.1.comp (contDiff_id.sub contDiff_const)),?_,?_⟩
  · have b := (v.outside (x := 0-3) (by norm_num)).comp 0 (t 0)
    have w := (h.2.2.2.2.1.add b).deriv
    rw [zero_mul,add_zero] at w
    exact w
  · have a : HasDerivAt (lift q) T (3-3) := by rw [sub_self]; exact v.2.2.2.2.1
    have w := ((h.outside (x:=3) (by norm_num)).add
      (a.comp (h := fun x : ℝ ↦ x-3) 3 (t 3))).deriv
    rw [mul_one,zero_add] at w
    exact w

public theorem unweighted_slope :
    ∃ p, Tangent (volume.real attracting) p ∧
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2*((deriv (lift p) 0 : ℝ) : ℂ) := by
  obtain ⟨f,c⟩ := compact_lift (f := fun n ↦ (Grid.selected n).card) selected_rows inside_sum
  refine ⟨f,c,?_⟩
  rw [c.2.2.2.2.1.deriv,attracting_integral,unweighted_integral]

public theorem simultaneous_slopes :
    ∃ p q, Elementary p ∧ Elementary q ∧ ContDiff ℝ 1 (pair p q) ∧
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2*((deriv (pair p q) 0 : ℝ) : ℂ) ∧
      volume.real M = 36-deriv (pair p q) 3 ∧
      volume.real exceptional = 36-(deriv (pair p q) 3+deriv (pair p q) 0) ∧
      F 1 = 1-(36-deriv (pair p q) 3)/π := by
  obtain ⟨f,a,e⟩ := unweighted_slope
  obtain ⟨g,b⟩ := compact_lift (f := fun n ↦ (Grid.escaped n).card) escaped_rows outside_sum
  obtain ⟨c,i,o⟩ := a.joint b
  refine ⟨f,g,a.1,b.1,c,?_,by rw [o]; ring,?_,?_⟩
  · rwa [i,← a.2.2.2.2.1.deriv]
  · rw [i,o,attracting,← Grid.sum_area,period_sum.tsum_eq]
    ring
  · rw [o,sub_sub_cancel,area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne']
    ring

end
end MandelbrotArea.ArithmeticTerm
