module

public import MandelbrotArea.MatchedSideBasic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exponential comparisons for the two passage thresholds
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {p q : ℝ}

public theorem reach_six (v : 0 < p) (w : p < q) (l : 6 ≤ reach p q) :
    1000000*p ≤ q := by
  rw [reach, le_div_iff₀ Real.pi_pos] at l
  apply (le_div_iff₀ v).mp
  calc
    (1000000 : ℝ) ≤ (5/2 : ℝ)^18 := by norm_num
    _ ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.exp_one_gt_d9]) _
    _ = Real.exp 18 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (Real.log (q/p)) :=
      Real.exp_le_exp.mpr (by linarith only [Real.pi_gt_three, l])
    _ = q/p := Real.exp_log (div_pos (v.trans w) v)

private theorem exp_pi_bound : Real.exp π < 25 := by
  have h : Real.exp 3 ≤ (11/4 : ℝ)^3 := by
    calc
      Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (11/4 : ℝ)^3 := pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith only [Real.exp_one_lt_d9]) _
  calc
    Real.exp π < Real.exp (3 + 3/20) := Real.exp_lt_exp.mpr (by linarith only [Real.pi_lt_d2])
    _ = Real.exp 3 * Real.exp (3/20) := Real.exp_add _ _
    _ ≤ (11/4 : ℝ)^3 * (1 / (1 - 3/20)) :=
      mul_le_mul h (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
        (Real.exp_pos _).le (by norm_num)
    _ < 25 := by norm_num

public theorem reach_two (v : 0 < p) (w : 625*p < q) : 2 < reach p q := by
  have d : 0 < q := (mul_pos (by norm_num) v).trans w
  rw [reach, lt_div_iff₀ Real.pi_pos, Real.lt_log_iff_exp_lt (div_pos d v)]
  calc
    Real.exp (2*π) = Real.exp π ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (25 : ℝ)^2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_pi_bound.le _
    _ = 625 := by norm_num
    _ < q/p := (lt_div_iff₀ v).mpr w

end MandelbrotArea.Periods.Renorm.Coverage.Surface
