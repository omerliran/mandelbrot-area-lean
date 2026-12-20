module

public import MandelbrotArea.OrbitPowerBalance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The two inverse disk inequalities cannot both be strict
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

/-- Complementary choices of the two inverse radii. -/
public lemma factor (p : 0 < b) (u : b < 1) :
    term b * term (1-b) ≤ b*(1-b)*(1-term b)*(1-term (1-b)) := by
  have w : 0 < b*(1-b) := mul_pos p (sub_pos.mpr u)
  have l : b*(1-b)*mix (b*(1-b)) = (1-b*(1-b))*(term b*term (1-b)) := by
    rw [mix,product_id p u]
    ring
  linarith only [l,mul_le_mul_of_nonneg_left (balance p u) w.le]

public lemma conflict (p : 0 < b) (u : b < 1) (d : 0 < R)
    (v : b*R < (1+b)^2*(r+b*R)*(1-b)^exponent)
    (w : (1-b)*r < (1+(1-b))^2*(R+(1-b)*r)*b^exponent) : False := by
  have g := sub_pos.mpr u
  have Z : 0 < term (1-b) := by
    rw [term,show 2-(1-b)=1+b by ring]
    positivity
  have U : term b ≤ 1 := by
    have e : 0 ≤ mix (b*(1-b)) := by
      have l : 0 < 1-b*(1-b) := by nlinarith only [sq_nonneg (b-1/2)]
      unfold mix
      positivity
    linarith only [balance p u,e,Z]
  have V : b*R*(1-term (1-b)) < term (1-b)*r := by
    rw [term,show 2-(1-b)=1+b by ring]
    linarith only [v]
  have W : (1-b)*r*(1-term b) < term b*R := by
    rw [term,show 2-b=1+(1-b) by ring]
    linarith only [w]
  linarith only [mul_le_mul_of_nonneg_left V.le (mul_nonneg g.le (sub_nonneg.mpr U)),
    mul_lt_mul_of_pos_left W Z,mul_le_mul_of_nonneg_left (factor p u) d.le]

public lemma earlier_power (u : 0 < X) (v : 0 < Y) (g : 0 ≤ B)
    (k : 1 ≤ X^exponent*A) (h : Y^exponent*B < 1)
    (e : 0 < R) (q : R*A ≤ r*B) :
    R < r*(X/Y)^exponent := by
  have f := Real.rpow_pos_of_pos u exponent
  have t := Real.rpow_pos_of_pos v exponent
  have a := pos_of_mul_pos_right (one_pos.trans_le k) f.le
  have j := pos_of_mul_pos_left ((mul_pos e a).trans_le q) g
  rw [Real.div_rpow u.le v.le,← mul_div_assoc,lt_div_iff₀ t]
  linarith only [mul_le_mul_of_nonneg_left q (mul_pos f t).le,
    mul_le_mul_of_nonneg_left k (mul_pos e t).le,
    mul_lt_mul_of_pos_left h (mul_pos j f)]

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
