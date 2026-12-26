module

public import MandelbrotArea.ShoreChartBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inverse Cayley coordinates away from the poles
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {b z w : ℂ}

public theorem flatten_reg (i : z ≠ b) : AnalyticAt ℂ (flatten b) z :=
  (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
    (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr i.symm)

public theorem bend_reg (b : ℂ) (i : w + Complex.I ≠ 0) : AnalyticAt ℂ (bend b) w :=
  (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
    (analyticAt_id.add analyticAt_const) i

private lemma numerator_ne (q : ‖b‖ = 1) : 2 * b * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (norm_pos_iff.mp (q.symm ▸ one_pos))) Complex.I_ne_zero

public theorem flatten_add (q : ‖b‖ = 1) (i : z ≠ b) : flatten b z + Complex.I ≠ 0 := by
  have d := sub_ne_zero.mpr i.symm
  rw [flatten,div_add' _ _ _ d,
    show Complex.I * (b+z) + Complex.I * (b-z) = 2*b*Complex.I by ring]
  exact div_ne_zero (numerator_ne q) d

public theorem bend_miss (q : ‖b‖ = 1) (i : w + Complex.I ≠ 0) : bend b w ≠ b := by
  apply Ne.symm
  rw [← sub_ne_zero,bend,sub_div' i,
    show b * (w+Complex.I) - b * (w-Complex.I) = 2*b*Complex.I by ring]
  exact div_ne_zero (numerator_ne q) i

public theorem bend_flatten (q : ‖b‖ = 1) (i : z ≠ b) : bend b (flatten b z) = z := by
  rw [bend,div_eq_iff (flatten_add q i),flatten]
  field_simp [sub_ne_zero.mpr i.symm]
  ring

public theorem flatten_bend (q : ‖b‖ = 1) (i : w + Complex.I ≠ 0) : flatten b (bend b w) = w := by
  rw [flatten,div_eq_iff (sub_ne_zero.mpr (bend_miss q i).symm),bend]
  field_simp [i]
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
