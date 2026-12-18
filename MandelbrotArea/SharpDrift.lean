module

public import MandelbrotArea.SharpWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A later phase adjustment changes each earlier coordinate by at most 8π/t
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

variable {t u : ℝ} {a b i j : ℕ}

public lemma drift_power (h : 1 ≤ t) (k : t ≤ u) (w : a+2 ≤ b)
    (d : u^b ≤ t^b+4*π) : (u^a - t^a)*t^2 ≤ 4*π := by
  have q : 0 ≤ t := by linarith
  have r := pow_le_pow_right₀ h (show 2 ≤ b-a by omega)
  have e := mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (pow_le_pow_left₀ q k a))
  refine e.trans ?_
  rw [sub_mul,← pow_add,Nat.add_sub_of_le (show a ≤ b by omega)]
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q k (b-a)) (pow_nonneg (q.trans k) a)
  rw [← pow_add,Nat.add_sub_of_le (show a ≤ b by omega)] at m
  linarith only [d,m]

public lemma drift (h : 1 ≤ t) (k : t ≤ u) (ij : i < j)
    (d : u^freq j ≤ t^freq j+4*π) : |wave i u - wave i t| ≤ 8*π/t := by
  have q : 0 < t := by linarith
  have p : (u - t)*t ≤ 4*π := by
    have e := drift_power h k (show 1+2 ≤ freq j by unfold freq;omega) d
    rw [pow_one,pow_one] at e
    exact (mul_le_mul_of_nonneg_left (by nlinarith : t ≤ t^2) (sub_nonneg.mpr k)).trans e
  have r := drift_power h k (show freq i+2 ≤ freq j by unfold freq;omega) d
  rw [wave,wave,show u*Real.sin (u^freq i) - t*Real.sin (t^freq i) =
      (u-t)*Real.sin (u^freq i) + t*(Real.sin (u^freq i)-Real.sin (t^freq i)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr k),abs_of_pos q]
  have e := Real.abs_sin_sub_sin_le (u^freq i) (t^freq i)
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ q.le k _))] at e
  have m := add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (u^freq i)) (sub_nonneg.mpr k))
    (mul_le_mul_of_nonneg_left e q.le)
  refine le_trans m ?_
  rw [le_div_iff₀ q]
  linarith only [p,r]

end
end MandelbrotArea.Sharp
