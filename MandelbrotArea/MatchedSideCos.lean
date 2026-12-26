module

public import MandelbrotArea.MatchedSideBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cotangent rank after changing the height

Control the cosine by its Lipschitz bound, then use the positive sine
on the strip to recover a lower bound for the rank.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {a b : ℝ}

public theorem cot_change (v : a ∈ Ioo (0:ℝ) 1) (w : b ∈ Ioo (0:ℝ) 1)
    (e : |b-a| ≤ 1/100)
    (r : |Real.cos (π*b) / Real.sin (π*b)| < 1/400) :
    -(1/25) < Real.cos (π*a) / Real.sin (π*a) := by
  have sa := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos v.1)
    (mul_lt_of_lt_one_right Real.pi_pos v.2)
  have sb := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos w.1)
    (mul_lt_of_lt_one_right Real.pi_pos w.2)
  rw [abs_div,abs_of_pos sb,div_lt_iff₀ sb] at r
  have diff := (abs_sub_abs_le_abs_sub _ _).trans (Real.abs_cos_sub_cos_le (π*a) (π*b))
  rw [← mul_sub,abs_mul,abs_of_pos Real.pi_pos,abs_sub_comm a b] at diff
  have c : |Real.cos (π*a)| < 7/200 := by
    linarith only [r,Real.sin_le_one (π*b),Real.pi_lt_d2,
      diff.trans (mul_le_mul_of_nonneg_left e Real.pi_pos.le)]
  have q : Real.cos (π*a)^2 < (7/200 : ℝ)^2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 7/200)])
  have s : 9/10 < Real.sin (π*a) := by
    nlinarith only [sa,q,Real.sin_sq_add_cos_sq (π*a)]
  apply (lt_div_iff₀ sa).mpr
  linarith only [s,(abs_lt.mp c).1]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
