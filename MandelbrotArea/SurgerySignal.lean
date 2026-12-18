module

public import MandelbrotArea.SurgeryNear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Testing for a nearby root using only logarithmic derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Detector

/-- Tests only the first 10 n coefficients of the logarithmic derivative
when the ratio between the maximum norm and the base value is at most 2^n. -/
@[expose] public def signal (f : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ m < 10*n, 2*(n:ℝ)*(m+1)*8^(m+1) < ‖logarithmic f m‖

public theorem Control.weak (b : Control f n) (v : 0 < n)
    (w : ∀ z, ‖z‖ < 1/4 → f z ≠ 0) (m : ℕ) :
    ‖logarithmic f m‖ ≤ 2*(n:ℝ)*(m+1)*8^(m+1) := by
  have a : (1:ℝ) < 2^n := one_lt_pow₀ (by norm_num) v.ne'
  have p : ball (0:ℂ) (2*(1/8)) ⊆ closedBall 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have l := log_bound (b.analytic.mono p) (by norm_num)
    (fun z x ↦ w z (by rw [mem_ball_zero_iff] at x; linarith)) a
    (fun z x ↦ b.bounded z (p x)) m
  rw [Real.log_pow] at l
  have y : Real.log 2 ≤ 1 := by
    have k := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith only [k]
  have q : (1/8:ℝ)^(m+1)*‖logarithmic f m‖ ≤ 2*(n:ℝ)*(m+1) := by
    apply l.trans
    have r := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (m:ℝ)+1)]
  rw [one_div,inv_pow,inv_mul_eq_div] at q
  exact (div_le_iff₀ (by positivity)).mp q

public theorem Control.sound (b : Control f n) (u : signal f n) :
    ∃ z, ‖z‖ < 1/4 ∧ f z = 0 := by
  obtain ⟨m,d,h⟩ := u
  by_contra! w
  exact h.not_ge (b.weak (by omega) w m)

public lemma suppress (h : ‖a‖ ≤ 1/32)
    (b : ‖x‖ ≤ 2*(n:ℝ)*(m+1)*8^(m+1)) :
    ‖a^(m+1) * x‖ ≤ 2*(n:ℝ)*(1/2)^(m+1) := by
  have q : (m:ℝ)+1 ≤ 2^(m+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=m+1)).le
  rw [norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h _) (b.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q
      (by positivity : 0 ≤ 2*(n:ℝ))) (by positivity))) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [mul_assoc (2*(n:ℝ)),← mul_pow,mul_left_comm,← mul_pow]
  norm_num

end Detector

end
end MandelbrotArea.Periods.Surgery
