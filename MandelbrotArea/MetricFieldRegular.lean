module

public import MandelbrotArea.MetricFieldBasic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local regularity of the logarithmic density and its differential
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {v : ℂ → ℂ} {z : ℂ}

public theorem chartLog_smooth (a : AnalyticAt ℂ v z) (i : v z ∈ disk) (q : deriv v z ≠ 0) :
    ContDiffAt ℝ 2 (chartLog v) z := by
  have f : ContDiffAt ℝ 2 v z := a.contDiffAt.restrict_scalars ℝ
  have g : ContDiffAt ℝ 2 (deriv v) z := a.deriv.contDiffAt.restrict_scalars ℝ
  have l := (g.norm ℝ q).log (norm_ne_zero_iff.mpr q)
  exact (contDiffAt_const.add l).sub
    ((contDiffAt_const.sub (f.norm_sq ℝ)).log (disk_gap i).ne')

public theorem correction_smooth (a : AnalyticAt ℂ v z) (i : v z ∈ disk) :
    ContDiffAt ℝ 1 (correction v) z := by
  have f : ContDiffAt ℝ 1 v z := a.contDiffAt.restrict_scalars ℝ
  have b : ContDiffAt ℝ 1 (fun w => (1 - (‖v w‖^2 : ℝ) : ℂ)) z :=
    contDiffAt_const.sub (Complex.ofRealCLM.contDiff.contDiffAt.comp z (f.norm_sq ℝ))
  have n : (1 - (‖v z‖^2 : ℝ) : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      Complex.ofReal_ne_zero.mpr (disk_gap i).ne'
  unfold correction
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.mul (Faber.form_cont a a)).mul (b.inv n)

public theorem preSchwarz_reg (a : AnalyticAt ℂ v z) (q : deriv v z ≠ 0) :
    AnalyticAt ℂ (preSchwarz v) z :=
  a.deriv.deriv.div a.deriv q

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
