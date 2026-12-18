module

public import MandelbrotArea.DiskSegment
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
# The exponent for a comparison at two earlier visits
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Optimal

open Real
variable {x y t b u v s r R : ℝ} {c : ℂ} {n i j m : ℕ}

/-- The exponent is chosen for a derivative ratio of 4/27 when the
two distances coincide. -/
@[expose] public def exponent : ℝ := log (27/4) / log 2
@[expose] public def share : ℝ := (4/3)/exponent

public lemma exponent_pos : 0 < exponent :=
  div_pos (log_pos (by norm_num)) (log_pos (by norm_num))

public lemma exponent_lt : exponent < 3 := by
  have v := log_lt_log (by norm_num : (0:ℝ) < 27/4) (by norm_num : (27:ℝ)/4 < 2^3)
  rw [log_pow] at v
  rw [exponent,div_lt_iff₀ (log_pos (by norm_num))]
  exact_mod_cast v

public lemma share_pos : 0 < share := div_pos (by norm_num) exponent_pos

public lemma share_lower : 4/9 < share := by
  rw [share,lt_div_iff₀ exponent_pos]
  linarith only [exponent_lt]

public lemma cancel : exponent * share = 4/3 := mul_div_cancel₀ _ exponent_pos.ne'

public lemma at_two : (2:ℝ)^exponent = 27/4 := by
  rw [Real.rpow_def_of_pos (by norm_num),exponent,
    mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',exp_log (by norm_num)]

@[expose] public def ratio (b : ℝ) := 2*b^2/(1-b)
@[expose] public def hurdle (b : ℝ) := 3*b/(2-b)
@[expose] public def difference (b : ℝ) := share*log (ratio b) - log (hurdle b)
@[expose] public def direction (b : ℝ) := share*(4+b^2/(1-b))-2

public lemma ratio_pos (p : 0 < b) (l : b < 1) : 0 < ratio b :=
  div_pos (by positivity) (by linarith)

public lemma hurdle_pos (p : 0 < b) (l : b < 1) : 0 < hurdle b :=
  div_pos (by positivity) (by linarith)

public lemma difference_half : difference (1/2) = 0 := by
  norm_num [difference,ratio,hurdle]

public lemma direction_half : 0 < direction (1/2) := by
  norm_num [direction]
  linarith only [share_lower]

public lemma direction_mono (p : 0 ≤ x) (h : x ≤ y) (q : y < 1) :
    direction x ≤ direction y := by
  unfold direction
  refine sub_le_sub ?_ le_rfl
  exact mul_le_mul_of_nonneg_left (by
    exact add_le_add le_rfl
      (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ p h 2) (by linarith) (by linarith)))
    share_pos.le

end Optimal

end
end MandelbrotArea.Periods.Renorm.Visits
