module

public import MandelbrotArea.OptimalDirection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The envelope of the radius estimates
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Optimal

open Real
variable {x y t b u v s r R : ℝ} {c : ℂ} {n i j m : ℕ}

@[expose] public def balance (b : ℝ) :=
  exponent*log (1+(ratio b)^share) + log (1-b) - 3*log (1+b)

@[expose] public def factor (b : ℝ) :=
  2*(2-b)^2 / (3*b*(1-b)*(1+b)*(1+(ratio b)^share))

public lemma factor_pos (p : 0 < b) (l : b < 1) : 0 < factor b := by
  have a : 0 < 2-b := by linarith
  have d := sub_pos.mpr l
  have k := ratio_pos p l
  unfold factor;positivity

public lemma slope (p : 0 < b) (l : b < 1) :
    HasDerivAt balance (factor b * ((ratio b)^share-hurdle b)) b := by
  have d := ratio_pos p l
  have w := sub_pos.mpr l
  have u : 0 < 2-b := by linarith
  have v : 0 < 1+(ratio b)^share := by positivity
  have x := hasDerivAt_id' b
  have y := (ratio_deriv p l).rpow_const (p:=share) (Or.inl d.ne')
  have g := ((((y.const_add 1).log v.ne').const_mul exponent).add
    ((x.const_sub 1).log w.ne')).sub
      (((x.const_add 1).log (by dsimp;positivity)).const_mul 3)
  apply g.congr_deriv
  rw [rpow_sub_one d.ne']
  have k : 0 < 1+b := by linarith
  unfold factor hurdle
  field_simp
  linear_combination (3 * (2-b) * (1+b) * (ratio b)^share) * cancel

public lemma sign (p : 0 < b) (l : b < 1) :
    (0 ≤ deriv balance b ↔ 0 ≤ difference b) ∧
    (deriv balance b ≤ 0 ↔ difference b ≤ 0) := by
  have j := ratio_pos p l
  have k := hurdle_pos p l
  have v := rpow_pos_of_pos j share
  rw [(slope p l).deriv,difference,← log_rpow j]
  simp only [mul_nonneg_iff_of_pos_left (factor_pos p l),
    sub_nonneg,sub_nonpos,
    log_le_log_iff k v,log_le_log_iff v k]
  rw [true_and,← mul_zero (factor b),mul_le_mul_iff_right₀ (factor_pos p l),sub_nonpos]

public lemma balance_zero : balance 0 = 0 := by
  simp [balance,ratio,Real.zero_rpow share_pos.ne']

public lemma balance_half : balance (1/2) = 0 := by
  have e : exponent*log 2 = log ((27:ℝ)/4) :=
    div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [balance,show ratio (1/2) = 1 by norm_num [ratio],Real.one_rpow,
    show (1:ℝ)+1 = 2 by norm_num,e,← log_mul (by norm_num) (by norm_num),
    show (3:ℝ)*log (1+1/2) = log ((1+1/2)^3) by rw [log_pow];norm_num]
  norm_num

end Optimal

end
end MandelbrotArea.Periods.Renorm.Visits
