module

public import MandelbrotArea.RailJacobianBasic
import Ray.Misc.Complex
import Mathlib.Tactic.Linarith

/-!
# Bounding the Jacobian of the pair of rail coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {z : ℂ}

public theorem rail_det_le (d : DifferentiableAt ℂ f z)
    (p : ∀ w : ℂ, fderiv ℝ (railCoordinates f) z w = xy (w.re,(w * deriv f z).re)) :
    |(fderiv ℝ (railCoordinates f) z).det| ≤ 1 + |(fderiv ℝ f z).det| := by
  rw [Complex.fderiv_det d, abs_sq, MandelbrotArea.Periods.Surgery.det_plane]
  simp only [p, xy_re, xy_im, Complex.one_re, Complex.I_re, Complex.I_mul_re,
    one_mul, zero_mul, sub_zero, abs_neg]
  refine (Complex.abs_im_le_norm _).trans ?_
  linarith only [sq_nonneg (‖deriv f z‖ - 1/2)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
