module

public import MandelbrotArea.CoverMetricBasic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The disk density in the upper half-plane coordinate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {L₀ R₀ z : ℂ}

public theorem Ends.target_norm (d : Ends L₀ R₀) (i : z ∈ disk) :
    ‖deriv (target L₀ R₀) z‖ = 2 / ‖R₀-z‖^2 := by
  have num := ((hasDerivAt_id' z).const_add R₀).const_mul Complex.I
  have den := (hasDerivAt_id' z).const_sub R₀
  have h := (num.fun_div den (sub_ne_zero.mpr (d.ne_right i).symm)).sub_const (flatten R₀ L₀)
  have e : deriv (target L₀ R₀) z = 2 * Complex.I * R₀ / (R₀-z)^2 := by
    exact h.deriv.trans (by ring)
  rw [e,norm_div,norm_pow,norm_mul,norm_mul,d.right,Complex.norm_I]
  norm_num

public theorem Ends.target_metric (d : Ends L₀ R₀) (i : z ∈ disk) :
    diskDensity z * (target L₀ R₀ z).im = ‖deriv (target L₀ R₀) z‖ := by
  rw [d.target_norm i,d.height,flatten_im d.right,diskDensity]
  exact div_mul_div_cancel₀ (disk_gap i).ne'

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
