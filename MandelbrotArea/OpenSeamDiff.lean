module

public import MandelbrotArea.OpenSeamBasic
import Mathlib.Tactic.Linarith

/-!
# Continuity and boundary values of the tapered difference
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ} {z : ℂ}

public theorem seamDiff_cont (c : ContinuousOn f (closedBall 0 1)) (y : ℂ) :
    ContinuousOn (seamDiff f y) (closedBall 0 1) := by
  unfold seamDiff
  exact (c.sub (c.comp seamBack_cont.continuousOn seamBack_maps)).sub
    ((continuous_const.sub seamScale_cont).smul continuous_const).continuousOn

public theorem seamDiff_odd (f : ℂ → ℂ) (y : ℂ) (z : ℂ) (h : z ∈ sphere (0 : ℂ) 1) :
    seamDiff f y (-z) = -seamDiff f y z := by
  have hn : -z ∈ sphere (0 : ℂ) 1 := by
    simpa only [mem_sphere, dist_zero_right, norm_neg] using h
  simp only [seamDiff, seamBack_neg h, seamBack_neg hn, seamScale_unit h,
    seamScale_unit hn, neg_neg, sub_self, zero_smul, sub_zero, neg_sub]

public theorem seamDiff_inner (f : ℂ → ℂ) (y : ℂ) (h : ‖z‖ ≤ 1/2) :
    seamDiff f y z = f z - y := by
  have q : seamScale z = 0 := by
    rw [seamScale, max_eq_left (by linarith : 2 * ‖z‖ - 1 ≤ 0)]
  simp only [seamDiff, seamBack, q, neg_zero, zero_smul, sub_zero, one_smul,
    sub_sub_sub_cancel_right]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
