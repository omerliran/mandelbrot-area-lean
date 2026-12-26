module

public import MandelbrotArea.CoreColumnBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integrating the normalized column height
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {p q : ℝ}

public theorem roof_integral (i : 0 < p) (j : p < q) :
    π^2 * (∫ x in baseSpan p q, roof p q x) = (q-p)/(q+p) := by
  have k := i.trans j
  have h : abscissa p ≤ abscissa q :=
    div_le_div_of_nonneg_right (Real.log_le_log i j.le) Real.pi_pos.le
  let A := fun x : ℝ =>
    (Real.exp (π*x) - p*q*Real.exp (-(π*x))) / (2*π^2*(p+q))
  have d (x : ℝ) : HasDerivAt A (roof p q x) x := by
    have e := (hasDerivAt_id' x).const_mul π
    convert (e.exp.sub (e.neg.exp.const_mul (p*q))).div_const (2*π^2*(p+q)) using 1
    simp only [roof, Pi.neg_apply]
    field_simp
    ring
  rw [baseSpan, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      ((roof_cont p q).intervalIntegrable _ _)]
  dsimp only [A]
  rw [Real.exp_neg, Real.exp_neg, exp_abscissa k, exp_abscissa i]
  field_simp
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
