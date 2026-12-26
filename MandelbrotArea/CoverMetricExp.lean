module

public import MandelbrotArea.CoverMetricBasic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Strip density under the exponential chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {z : ℂ}

/-- The exponential chart pulls the half-plane density back to the strip. -/
public theorem unfold_metric (i : z ∈ band 1) :
    bandDensity z * (unfoldLevel z).im = ‖deriv unfoldLevel z‖ := by
  have s := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos i.1)
    (mul_lt_of_lt_one_right Real.pi_pos i.2)
  have d := ((hasDerivAt_id' z).const_mul (π:ℂ)).cexp
  unfold unfoldLevel bandDensity
  rw [d.deriv, mul_one, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.exp_im, Complex.im_ofReal_mul,
    mul_left_comm, div_mul_cancel₀ _ s.ne']

/-- The logarithmic density has vanishing differential along the middle line. -/
public theorem band_log_middle (e : z.im = 1/2) :
    HasFDerivAt (fun w => Real.log (bandDensity w)) (0 : ℂ →L[ℝ] ℝ) z := by
  have c : Real.cos (π * z.im) = 0 := by rw [e, mul_one_div, Real.cos_pi_div_two]
  have n : Real.sin (π * z.im) ≠ 0 := by rw [e, mul_one_div, Real.sin_pi_div_two]; exact one_ne_zero
  have s := ((hasDerivAt_id' z.im).const_mul π).sin
  have l := ((s.inv n).const_mul π).log (mul_ne_zero Real.pi_ne_zero (inv_ne_zero n))
  simpa [bandDensity, comp_def, div_eq_mul_inv, c] using
    l.comp_hasFDerivAt z Complex.imCLM.hasFDerivAt

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
