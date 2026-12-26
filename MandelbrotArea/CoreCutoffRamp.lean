module

public import MandelbrotArea.CoreCutoffAssembly

/-!
# Differential of the smooth transition in a real potential
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {H₀ : ℂ → ℝ} {z : ℂ}

private theorem ramp_deriv (a : DifferentiableAt ℝ H₀ z) (s : ℝ) :
    HasFDerivAt (fun t ↦ Real.smoothTransition (H₀ t - s))
      (deriv Real.smoothTransition (H₀ z - s) • fderiv ℝ H₀ z) z := by
  have b : DifferentiableAt ℝ Real.smoothTransition (H₀ z - s) :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by decide)
  exact b.hasDerivAt.comp_hasFDerivAt z (a.hasFDerivAt.sub_const s)

public theorem ramp_diff (a : DifferentiableAt ℝ H₀ z) (s : ℝ) :
    DifferentiableAt ℝ (fun t => Real.smoothTransition (H₀ t - s)) z :=
  (ramp_deriv a s).differentiableAt

public theorem ramp_apply (a : DifferentiableAt ℝ H₀ z) (s : ℝ) (w : ℂ) :
    fderiv ℝ (fun t => Real.smoothTransition (H₀ t - s)) z w =
      deriv Real.smoothTransition (H₀ z - s) * (slope H₀ z * w).re := by
  rw [(ramp_deriv a s).fderiv,smul_apply,smul_eq_mul,slope_apply]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
