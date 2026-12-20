module

public import MandelbrotArea.CubicOrbit
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A reciprocal derivative exponent below three
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

/-- The exponent is chosen so that 2^p = 27/4. -/
@[expose] public def fraction : ℝ := Real.log (27/16)/Real.log 2

@[expose] public def exponent : ℝ := 2+fraction

public lemma fraction_id : (2:ℝ)^fraction = 27/16 := by
  have d := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num),fraction,mul_div_cancel₀ _ d.ne',
    Real.exp_log (by norm_num)]

public lemma exponent_id : (2:ℝ)^exponent = 27/4 := by
  rw [exponent,Real.rpow_add (by norm_num),fraction_id,Real.rpow_two]
  norm_num

public lemma fraction_limits : 3/4 ≤ fraction ∧ fraction ≤ 7/9 := by
  have d := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have u := Real.log_le_log (by norm_num : (0:ℝ) < 2^3)
    (by norm_num : (2:ℝ)^3 ≤ (27/16)^4)
  have v := Real.log_le_log (by norm_num : (0:ℝ) < (27/16)^9)
    (by norm_num : (27/16:ℝ)^9 ≤ 2^7)
  rw [Real.log_pow,Real.log_pow] at u v
  norm_num only [Nat.cast_ofNat] at u v
  rw [fraction,le_div_iff₀ d,div_le_iff₀ d]
  constructor <;> linarith only [u,v]

public lemma exponent_pos : 0 < exponent := by
  rw [exponent]
  linarith only [fraction_limits.1]

public lemma exponent_lt_three : exponent < 3 := by
  rw [exponent]
  linarith only [fraction_limits.2]

/-- The two elementary tangent bounds are exact at 1 and 1/2. -/
public lemma tangent (e : 0 ≤ x) : x^fraction ≤ 1+fraction*(x-1) := by
  simpa only [add_sub_cancel] using rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x-1 by linarith only [e])
    (by linarith only [fraction_limits.1] : 0 ≤ fraction)
    (by linarith only [fraction_limits.2])

public lemma half_tangent (e : 0 ≤ x) :
    x^fraction ≤ 16/27*(1+fraction*(2*x-1)) := by
  have z := tangent (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) e)
  rw [Real.mul_rpow (by norm_num) e,fraction_id] at z
  linarith only [z]

public lemma quarter_tangent (e : 0 ≤ x) :
    x^fraction ≤ 256/729*(1+fraction*(4*x-1)) := by
  have z := tangent (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) e)
  have h : (4:ℝ)^fraction = (27/16)^2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),fraction_id,sq]
  rw [Real.mul_rpow (by norm_num) e,h] at z
  linarith only [z]

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
