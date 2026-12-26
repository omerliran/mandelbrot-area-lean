module

public import MandelbrotArea.CoreColumnBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angle above the middle line in the exponential chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {z : ℂ}

public theorem unfold_norm (z : ℂ) : ‖unfoldLevel z‖ = Real.exp (π*z.re) := by
  simp [unfoldLevel,Complex.norm_exp,Complex.mul_re]

public theorem unfold_re (z : ℂ) : (unfoldLevel z).re = -(Real.exp (π*z.re) * Real.sin (tilt z)) := by
  have e : π*z.im = tilt z + π/2 := by unfold tilt; ring
  simp [unfoldLevel,Complex.exp_re,Complex.mul_re,Complex.mul_im,e,Real.cos_add_pi_div_two]

public theorem tilt_sign (a : 0 < tilt z) (b : tilt z < 1/2) :
    z ∈ band 1 ∧ (unfoldLevel z).re < 0 ∧
      -2 * (unfoldLevel z).re < ‖unfoldLevel z‖ := by
  rw [unfold_re,unfold_norm]
  have p := Real.exp_pos (π*z.re)
  have d := Real.sin_pos_of_pos_of_lt_pi a (b.trans (by linarith [Real.pi_gt_three]))
  refine ⟨?_,neg_neg_of_pos (mul_pos p d),?_⟩
  · unfold tilt at a b
    constructor <;> apply (mul_lt_mul_iff_right₀ Real.pi_pos).mp <;> linarith [Real.pi_gt_three]
  · linarith only [mul_lt_mul_of_pos_left ((Real.sin_lt a).trans b) p]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
