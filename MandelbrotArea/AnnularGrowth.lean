module

public import MandelbrotArea.TwoIterates
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The accumulated error in an annular block

A single geometric sum controls the full error budget. The powers
of the final derivative cancel before the sum is taken.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


namespace Annulus

open BlockData

variable {W : Window} {s : ℂ} {i m : ℕ} (r : Annulus W s m)
include r

public lemma positive : 0 < m := lt_of_lt_of_le (by decide) r.length

public lemma H0 : H (W.param s) W.q 0 = 1 := by
  rw [H,Nat.zero_add,mul_one,div_self (norm_ne_zero_iff.mpr (r.good.before r.inside))]

public lemma H_growth (p : i < m) :
    42/25 * H (W.param s) W.q i ≤ H (W.param s) W.q (i+1) := by
  apply (mul_le_mul_iff_left₀ (r.good.vpos r.inside)).mp
  rw [mul_assoc,r.good.factors r.inside,r.good.factors r.inside]
  exact r.growth p

public lemma H_large (p : i ≤ m) : (42/25:ℝ)^i ≤ H (W.param s) W.q i := by
  induction i with
  | zero => rw [pow_zero,r.H0]
  | succ i ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le p)) (by norm_num)).trans (r.H_growth p)

public lemma H_one (p : i ≤ m) : 1 ≤ H (W.param s) W.q i :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 42/25)).trans (r.H_large p)

public lemma H_end : 250000000000000 ≤ H (W.param s) W.q m := by
  have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 42/25) r.length
  exact (le_trans (by norm_num : (250000000000000:ℝ) ≤ (42/25)^64) t).trans (r.H_large le_rfl)

public lemma J_simple : deriv (critical (W.q*(m+1)-1)) (W.param s) ≠ 0 := by
  intro e
  have t := r.lower r.positive le_rfl
  rw [Window.U_original,e,zero_mul,zero_div,norm_zero] at t
  linarith [norm_nonneg (W.V s m)]

public lemma J_relative (p : i ≤ m) :
    J (W.param s) W.q m i ≤ 520 * P (W.param s) W.q m i := by
  have b : ‖W.U s i‖ * ‖W.V s m‖ ≤ 520 * (‖W.V s i‖ * ‖W.U s m‖) := by
    linarith [mul_le_mul_of_nonneg_right (r.upper p) (norm_nonneg (W.V s m)),
      mul_le_mul_of_nonneg_left (r.lower r.positive le_rfl) (norm_nonneg (W.V s i)),
      norm_nonneg (W.V s i),norm_nonneg (W.V s m)]
  have j : 0 < H (W.param s) W.q m := zero_lt_one.trans_le (r.H_one le_rfl)
  have k := norm_pos_iff.mpr r.J_simple
  have a := r.good.vpos r.inside
  have t := W.pos_t
  have g := W.pos_r
  rw [← r.good.factors r.inside m,← r.good.factors r.inside i,
    Window.U_original,Window.U_original,norm_div,norm_div,norm_mul,norm_mul] at b
  rw [J,P]
  field_simp at b ⊢
  linarith

public lemma amount_le (p : i ≤ m) :
    amount (W.param s) W.q m i ≤ 1050 * P (W.param s) W.q m i := by
  have l : P (W.param s) W.q m 0 ≤ P (W.param s) W.q m i := by
    rw [P,P,r.H0]
    exact div_le_div_of_nonneg_right (r.H_one p) (sq_nonneg _)
  have j : 0 ≤ P (W.param s) W.q m i :=
    div_nonneg (zero_le_one.trans (r.H_one p)) (sq_nonneg _)
  rw [amount]
  linarith [r.J_relative p,r.J_relative (Nat.zero_le m)]

public lemma P_pos (p : i ≤ m) : 0 < P (W.param s) W.q m i :=
  div_pos (zero_lt_one.trans_le (r.H_one p)) (sq_pos_of_pos (zero_lt_one.trans_le (r.H_one le_rfl)))

public lemma charge {j : ℕ} (p : i ≤ m) (v : j ≤ m) :
    amount (W.param s) W.q m i ^ 2 / P (W.param s) W.q m j ≤
      1050^2 * (P (W.param s) W.q m i ^ 2 / P (W.param s) W.q m j) := by
  have h : 0 ≤ amount (W.param s) W.q m i := by
    unfold amount J P H
    positivity
  rw [← mul_div_assoc,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h (r.amount_le p) _) (r.P_pos v).le

end Annulus

end
end MandelbrotArea.Periods.Renorm
