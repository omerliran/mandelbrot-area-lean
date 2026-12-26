module

public import MandelbrotArea.MetricFieldBasic

/-!
# Real differential of the logarithm of a holomorphic speed
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {f : ℂ → ℂ} {z : ℂ}

/-- Normalizing by the value at the base point places the logarithm
near one, even when the original value lies on the branch cut. -/
private lemma log_norm_deriv (a : AnalyticAt ℂ f z) (q : f z ≠ 0) :
    HasFDerivAt (fun w => Real.log ‖f w‖)
      (Complex.reCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z / f z)).restrictScalars ℝ)) z := by
  have i : f z / f z ∈ Complex.slitPlane := by
    rw [div_self q]
    exact Complex.one_mem_slitPlane
  have d : HasDerivAt (fun w => Complex.log (f w / f z) + Complex.log (f z))
      (deriv f z / f z) z := by
    simpa only [div_self q, div_one] using
      (((a.differentiableAt.hasDerivAt.div_const (f z)).clog i).add_const (Complex.log (f z)))
  refine (Complex.reCLM.hasFDerivAt.comp z
    (d.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [a.continuousAt.eventually_ne q] with w n
  change Real.log ‖f w‖ = (Complex.log (f w / f z) + Complex.log (f z)).re
  rw [Complex.add_re, Complex.log_re, Complex.log_re, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr n) (norm_ne_zero_iff.mpr q), sub_add_cancel]

public theorem log_norm_diff (a : AnalyticAt ℂ f z) (q : f z ≠ 0) :
    DifferentiableAt ℝ (fun w => Real.log ‖f w‖) z :=
  (log_norm_deriv a q).differentiableAt

public theorem log_norm_apply (a : AnalyticAt ℂ f z) (q : f z ≠ 0) (w : ℂ) :
    fderiv ℝ (fun t => Real.log ‖f t‖) z w = (deriv f z / f z * w).re := by
  rw [(log_norm_deriv a q).fderiv, mul_comm _ w]
  rfl

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
