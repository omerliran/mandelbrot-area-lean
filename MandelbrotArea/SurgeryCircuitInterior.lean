module

public import MandelbrotArea.SurgeryCircuitMultiplier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Polynomial losses for full repetitions on the inner multiplier disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

@[expose] public def testRadius (n : ℕ) := 1-1/(2*((n:ℝ)+1))

public lemma valid (n : ℕ) : 0 < testRadius n ∧ testRadius n < 1 := by
  have p : 1 < 2*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  unfold testRadius
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr p),sub_lt_self _ (by positivity)⟩

public lemma half (l : k ≤ n) : (1:ℝ)/2 ≤ testRadius n^k := by
  apply le_trans _ (pow_le_pow_of_le_one (valid n).1.le (valid n).2.le l)
  have p := (valid n).1
  rw [testRadius,sub_eq_add_neg] at p ⊢
  apply le_trans _ (one_add_mul_le_pow (by linarith) n)
  have y : (n:ℝ) * (1/(2*(n+1:ℝ))) ≤ 1/2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only
  linarith only [y]

public lemma inner (V : ↑components) (n : ℕ) (v : ‖z‖ ≤ testRadius n) :
    ‖dyn (Arc.extended V z) n‖ ≤ 128*(n+1:ℝ)^2*‖z‖^(n/period V) *
      ‖dyn (Arc.extended V z) (n%period V)‖ := by
  obtain ⟨p,l⟩ := valid n
  have t := multiplier V n p l v
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (half (Nat.div_le_self n (period V))) (sq_nonneg (1-testRadius n)))
    (norm_nonneg (dyn (Arc.extended V z) n))
  have y := k.trans t
  rw [testRadius,sub_sub_cancel] at y
  field_simp at y
  linarith only [y]

public theorem cumulative (V : ↑components) (n : ℕ) (v : z ∈ Renorm.disk) :
    min 1 ‖dyn (Dirichlet.g V z) n‖ ≤
      128*(n+1:ℝ)^2*4^(n%period V)*‖z‖^(n/period V) := by
  rw [← Arc.restrict V v]
  rcases le_total ‖z‖ (testRadius n) with l|l
  · have y := (cubic_chart V (ball_subset_closedBall v) (n%period V)).2
    rw [Nat.div_eq_of_lt (Nat.mod_lt _ (period_pos V)),pow_zero,mul_one] at y
    apply (min_le_right _ _).trans
    apply (inner V n l).trans
    rw [mul_right_comm _ (4^_)]
    exact mul_le_mul_of_nonneg_left y (by positivity)
  have y := (half (Nat.div_le_self n (period V))).trans
    (pow_le_pow_left₀ (valid n).1.le l _)
  have k : 2 ≤ 128*(n+1:ℝ)^2*4^(n%period V) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have b : 1 ≤ (n+1:ℝ) := by simp
    linarith only [one_le_pow₀ b (n:=2)]
  exact (min_le_left _ _).trans (by
    linarith only [mul_le_mul k y (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)])

end Circuit

end
end MandelbrotArea.Periods.Surgery
