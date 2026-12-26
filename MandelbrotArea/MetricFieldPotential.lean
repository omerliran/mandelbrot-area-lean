module

public import MandelbrotArea.MetricFieldBasic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Differential of the disk potential
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {v : ℂ → ℂ} {z : ℂ}

public theorem gap_diff (a : AnalyticAt ℂ v z) (i : v z ∈ disk) :
    DifferentiableAt ℝ (fun t => Real.log (1 - ‖v t‖^2)) z :=
  (((a.differentiableAt.restrictScalars ℝ).hasFDerivAt.norm_sq.const_sub 1).log
    (disk_gap i).ne').differentiableAt

/-- Taking the real part after multiplying by the negative correction
gives the directional derivative of the disk potential. -/
public theorem gap_apply (a : AnalyticAt ℂ v z) (i : v z ∈ disk) (w : ℂ) :
    fderiv ℝ (fun t => Real.log (1 - ‖v t‖^2)) z w = (-(correction v z) * w).re := by
  have d := (((a.differentiableAt.restrictScalars ℝ).hasFDerivAt.norm_sq).const_sub 1).log
    (disk_gap i).ne'
  have den : ((1 - ‖v z‖^2 : ℝ) : ℂ) = 1 - (‖v z‖^2 : ℝ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  rw [d.fderiv, smul_apply, smul_eq_mul, neg_apply, smul_apply,
    two_smul, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.inner, Faber.real_deriv a.differentiableAt, correction, Faber.form, ← den, neg_mul,
    div_mul_eq_mul_div, Complex.neg_re, Complex.div_ofReal_re, mul_assoc (2:ℂ), two_mul,
    Complex.add_re, show conj (v z) * deriv v z * w = w * deriv v z * conj (v z) by ring]
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
