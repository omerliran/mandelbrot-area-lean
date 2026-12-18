module

public import MandelbrotArea.ImaginaryCycle
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pulling back the critical point along the two inverse branches

Comparison on a circle gives roots with explicit errors. A sharper estimate
at the last preimage keeps the preceding point away from zero.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Imaginary

variable {W : Window} {A : Axis} {s w d x y : ℂ} {r : ℝ}

public lemma sum_lower (d x y : ℂ) :
    2*‖d‖ - ‖x-d‖ - ‖y-d‖ ≤ ‖x+y‖ := by
  have u := norm_sub_norm_le (2*d) (x+y)
  rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num,norm_sub_rev,
      show x+y-2*d=(x-d)+(y-d) by ring] at u
  linarith [norm_add_le (x-d) (y-d)]

variable (g : W.Good)
include g

public lemma approx (hs : Near A s) (hx : ‖x‖ ≤ 4) :
    ‖W.F s x-(A.t+x^2)‖ ≤ 11/1000 := by
  apply (norm_bridge _ (s+x^2) _).trans
  rw [add_sub_add_right_eq_sub]
  linarith [g.value (by linarith [hs.norm] : ‖s‖ ≤ 4) hx,show ‖s-A.t‖ ≤ 1/100 from hs]

public lemma pullback (hs : Near A s) (hr : 0 < r) (hd : ‖d‖+r ≤ 4)
    (e : r^2+11/1000+‖A.t+d^2-y‖ < 2*‖d‖*r) :
    ∃ z, ‖z-d‖ ≤ r ∧ W.F s z = y := by
  have df : Differentiable ℂ (fun z ↦ W.F s z-y) := by
    intro z
    have a : AnalyticAt ℂ (fun x : ℂ ↦ W.F s x) z :=
      (W.flat_entire _).comp (show AnalyticAt ℂ (fun x : ℂ ↦ (s,x^2)) z from
        analyticAt_const.prod (analyticAt_id.pow 2))
    exact a.differentiableAt.sub_const _
  have dg : Differentiable ℂ (fun z ↦ 2*d*(z-d)) :=
    fun _ ↦ (differentiableAt_const _).mul (differentiableAt_id.sub_const _)
  have cmp (z : ℂ) (hz : z ∈ sphere d r) : ‖W.F s z-y-2*d*(z-d)‖ < ‖2*d*(z-d)‖ := by
    rw [mem_sphere,dist_eq_norm] at hz
    rw [show W.F s z-y-2*d*(z-d) = (z-d)^2+(W.F s z-(A.t+z^2))+(A.t+d^2-y) by ring]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) ?_
    rw [norm_pow,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,hz]
    linarith [approx g hs (by linarith [norm_sub_norm_le z d] : ‖z‖ ≤ 4)]
  obtain ⟨z,hz,h⟩ := Return.zero_of_comparison hr df dg (mem_closedBall_self hr.le)
    (by simp) cmp
  rw [mem_closedBall,dist_eq_norm] at hz
  exact ⟨z,hz,sub_eq_zero.mp h⟩

public lemma last (hs : Near A s) : ∃ z, West A z ∧ W.F s z = 0 := by
  apply pullback g hs (by norm_num) (by linarith [A.b_bounds.2])
  rw [A.b_image,sub_zero,A.a_unit]
  linarith [A.b_bounds.1]

public lemma pull_a (hs : Near A s) (hy : West A y) :
    ∃ z, South A z ∧ W.F s z = y := by
  apply pullback g hs (by norm_num) (by linarith [A.a_unit])
  rw [A.a_image,norm_sub_rev,A.a_unit]
  unfold West at hy
  linarith

public lemma pull_b (hs : Near A s) (hy : South A y) :
    ∃ z, ‖z-A.b‖ ≤ 11/100 ∧ W.F s z = y := by
  apply pullback g hs (by norm_num) (by linarith [A.b_bounds.2])
  rw [A.b_image,norm_sub_rev]
  unfold South at hy
  linarith [A.b_bounds.1]

public lemma last_close (hs : Near A s) (hx : West A x) (hz : W.F s x = 0) :
    ‖x-A.model‖ ≤ 6/1000 := by
  have h := approx g hs (by linarith [hx.norm.2] : ‖x‖ ≤ 4)
  rw [hz,zero_sub,norm_neg] at h
  have a := norm_sub_le (A.t+x^2) (A.model^2+A.t)
  rw [show A.t+x^2-(A.model^2+A.t)=(x+A.model)*(x-A.model) by ring,norm_mul] at a
  have m : 197/100 ≤ ‖x+A.model‖ := by
    unfold West at hx
    linarith [sum_lower A.b x A.model,A.b_bounds.1,A.model_close]
  nlinarith [mul_le_mul_of_nonneg_right m (norm_nonneg (x-A.model)),A.model_value]

public lemma south_guard (hs : Near A s) (hx : South A x)
    (hy : 759/1000 ≤ ‖W.F s x-A.t‖) : 86/100 ≤ ‖x‖ := by
  have h := approx g hs (by linarith [hx.norm] : ‖x‖ ≤ 4)
  have e := norm_bridge (W.F s x) (A.t+x^2) A.t
  rw [add_sub_cancel_left,norm_pow] at e
  nlinarith [norm_nonneg x]

end Imaginary

end
end MandelbrotArea.Periods.Renorm
