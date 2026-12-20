module

public import MandelbrotArea.OrbitPowerInner
public import MandelbrotArea.OrbitPowerOuter
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An inequality symmetric in complementary time shares
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Visits.OrbitPower
noncomputable section

variable {c : ℂ} {i j k n m h : ℕ} {a b t x y r R X Y A B : ℝ}

@[expose] public def term (x : ℝ) := (2-x)^2*x^exponent

@[expose] public def mix (x : ℝ) := (1-x)*(2+x)^2*x*x^fraction

public lemma term_id (e : 0 < x) :
    term x = (x*(2-x))^2*x^fraction := by
  rw [term,exponent,Real.rpow_add e,Real.rpow_two]
  ring

public lemma term_le (e : 0 < x) : term x ≤ singleTerm fraction x := by
  rw [term_id e,singleTerm,mul_assoc ((x*(2-x))^2)]
  exact mul_le_mul_of_nonneg_left (half_tangent e.le) (sq_nonneg _)

public lemma product_id (p : 0 < b) (u : b < 1) :
    term b*term (1-b) = (2+b*(1-b))^2*(b*(1-b))^2*(b*(1-b))^fraction := by
  rw [term_id p,term_id (sub_pos.mpr u),Real.mul_rpow p.le (sub_nonneg.mpr u.le)]
  ring

public lemma mix_le (h : 0 ≤ t) (v : t ≤ 1) : mix t ≤ productTerm fraction t := by
  unfold mix productTerm
  rw [mul_assoc ((1-t)*(2+t)^2*t)]
  exact mul_le_mul_of_nonneg_left (quarter_tangent h)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr v) (sq_nonneg _)) h)

public lemma balance_half (p : 0 < b) (u : b ≤ 1/2) :
    term b + term (1-b) + mix (b*(1-b)) ≤ 1 := by
  have j : 0 < 1-b := by linarith only [u]
  have m := mix_le (mul_pos p j).le
    (by nlinarith only [sq_nonneg (b-1/2)] : b*(1-b) ≤ 1)
  rcases le_total b (1/4) with v|v
  · refine le_trans (add_le_add (add_le_add (term_le p) ?_) m) (outer_le p.le v)
    rw [term_id j,mul_pow,show 2-(1-b)=1+b by ring]
    exact mul_le_mul_of_nonneg_left (tangent j.le) (by positivity)
  exact le_trans (add_le_add (add_le_add (term_le p) (term_le j)) m) (inner_le v u)

public theorem balance (p : 0 < b) (u : b < 1) :
    term b + term (1-b) + mix (b*(1-b)) ≤ 1 := by
  rcases le_total b (1/2) with e|e
  · exact balance_half p e
  have h := balance_half (sub_pos.mpr u) (by linarith only [e])
  rwa [sub_sub_cancel,add_comm (term (1-b)),mul_comm (1-b)] at h

end
end MandelbrotArea.Periods.Renorm.Visits.OrbitPower
