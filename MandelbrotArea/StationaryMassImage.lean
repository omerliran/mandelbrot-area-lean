module

public import MandelbrotArea.StationaryChart
public import MandelbrotArea.StationaryComparison
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Ray.Dynamics.Multiple
import Ray.Misc.Complex

/-!
# Mass in affine coordinates

The complex pullback and the Jacobian weight differ by a continuous
factor of modulus one. This transfers complex integrability onto the
coordinate image and preserves the integral of the norm.
-/

open Set MeasureTheory

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- The differential in affine coordinates is integrable on the image
of an injective analytic branch and has the same absolute mass. -/
public theorem image_mass {Q G : ℂ → ℂ} {V K : Set ℂ} {X : ℂ} {r : ℝ}
    (pr : 0 < r) (op : IsOpen V) (a : AnalyticOnNhd ℂ G V) (inj : InjOn G V)
    (k : IsCompact K) (sub : K ⊆ V) (it : IntegrableOn (pull Q G) K) :
    IntegrableOn (pull Q (chart X r)) ((coord X r ∘ G) '' K) ∧
      (∫ x in ((coord X r ∘ G) '' K), ‖pull Q (chart X r) x‖) = mass Q G K := by
  let f := coord X r ∘ G
  have an : AnalyticOnNhd ℂ f V := fun z hz ↦ (coord_analytic X r _).comp (a z hz)
  have u : InjOn f V := fun _ hx _ hy e ↦ inj hx hy (coord_injective X pr e)
  have d : ∀ z ∈ K, HasFDerivWithinAt f (fderiv ℝ f z) K z :=
    fun z h ↦ ((an z (sub h)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have nz (z) (h : z ∈ K) := u.deriv_ne_zero op (sub h) (an z (sub h))
  have comp : chart X r ∘ f = G := funext fun z ↦ chart_coord _ _ pr
  have eq (z) (h : z ∈ K) : pull Q G z = deriv f z ^ 2 * pull Q (chart X r) (f z) := by
    have der := deriv_comp z (chart_analytic X r (f z)).differentiableAt
      (an z (sub h)).differentiableAt
    rw [comp] at der
    rw [pull, pull, der, mul_comm (deriv (chart X r) (f z)), mul_pow, mul_assoc,
      show chart X r (f z) = G z from congrFun comp z]
  constructor
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume k.measurableSet d (u.mono sub)]
    have dc : ContinuousOn (deriv f) K :=
      fun z h ↦ (an z (sub h)).deriv.continuousAt.continuousWithinAt
    have phase : ContinuousOn (fun z ↦ (‖deriv f z‖:ℂ)^2 / deriv f z^2) K :=
      ((Complex.continuous_ofReal.comp_continuousOn dc.norm).pow 2).div (dc.pow 2)
        (fun z h ↦ pow_ne_zero _ (nz z h))
    refine (it.mul_continuousOn phase k).congr_fun ?_ k.measurableSet
    intro z h
    simp only [Complex.fderiv_det (an z (sub h)).differentiableAt, abs_sq,
      Complex.real_smul, Complex.ofReal_pow, eq z h]
    rw [mul_comm (deriv f z^2), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 (nz z h)), mul_comm]
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume k.measurableSet d (u.mono sub), mass]
    refine setIntegral_congr_fun k.measurableSet ?_
    intro z h
    simp only [Complex.fderiv_det (an z (sub h)).differentiableAt, abs_sq, smul_eq_mul,
      eq z h, norm_mul, norm_pow]

end
end MandelbrotArea.Periods.Stationary
