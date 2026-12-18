module

public import MandelbrotArea.TriangleGuard
public import MandelbrotArea.ThetaGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A trigonometric correction with a quadratic rounding error
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

variable {x : ℝ}

@[expose] public def ripple (x : ℝ) := Real.sin (π*x)
@[expose] public def flat (x : ℝ) := x - Real.sin (x*(2*π))/(2*π)
@[expose] public def snap (x : ℝ) := (round x).toNat

public lemma snap_cast (h : 0 ≤ x) : (snap x:ℝ) = (round x : ℝ) := by
  have u : 0 ≤ round x := by
    by_contra! p
    have q : (round x:ℝ) ≤ -1 := by exact_mod_cast (show round x ≤ -1 by omega)
    linarith only [h,q,(abs_le.mp (abs_sub_round x)).2]
  exact_mod_cast Int.toNat_of_nonneg u

public lemma ripple_nat (m : ℕ) : ripple m = 0 := by
  rw [ripple,mul_comm,Real.sin_nat_mul_pi]

public lemma flat_nat (m : ℕ) : flat m = m := by
  have u := Real.sin_sub_nat_mul_two_pi 0 m
  rw [zero_sub,Real.sin_neg,Real.sin_zero,neg_eq_zero] at u
  rw [flat,u,zero_div,sub_zero]

public lemma flat_pos (h : 0 ≤ x) : 0 ≤ flat x := by
  rw [flat,sub_nonneg,div_le_iff₀ (by positivity : 0 < 2*π)]
  exact Real.sin_le (by positivity)

public lemma error (h : 0 ≤ x) : (x - (snap x:ℝ))^2 ≤ ripple x ^ 2 := by
  rw [snap_cast h]
  exact sq_le_sq.mpr (by unfold ripple;linarith only
    [AnalyticSum.near_int x,abs_nonneg (x-(round x:ℝ))])

public lemma approximate (h : 0 ≤ x) : |flat x - (snap x:ℝ)| ≤ 8 * ripple x ^ 2 := by
  let δ := x - (snap x:ℝ)
  have v : |δ| ≤ 1/2 := by unfold δ; rw [snap_cast h];exact abs_sub_round x
  have z : Real.sin (δ*(2*π)) = Real.sin (x*(2*π)) := by
    unfold δ;rw [sub_mul,Real.sin_sub_nat_mul_two_pi]
  have p : 0 < 2*π := by positivity
  have q := Real.abs_sub_sin_le (δ*(2*π))
  rw [z,abs_mul,abs_of_pos p] at q
  have y : flat x - (snap x:ℝ) = (δ*(2*π)-Real.sin (x*(2*π)))/(2*π) := by
    unfold flat δ
    field_simp
    ring
  rw [y,abs_div,abs_of_pos p,div_le_iff₀ p]
  refine q.trans ?_
  have b : |δ|^2 ≤ ripple x ^ 2 := by rw [sq_abs];exact error h
  have t : (2*π)^2 ≤ 64 := by nlinarith [Real.pi_lt_four]
  have u : |δ| * (2*π)^2 ≤ 48 := by nlinarith [abs_nonneg δ]
  calc
    _ = |δ|^2 * (|δ| *(2*π)^2) / 6 * (2*π) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ p.le
      linarith only [b,mul_le_mul_of_nonneg_left u (sq_nonneg |δ|)]

end
end MandelbrotArea.Sharp
