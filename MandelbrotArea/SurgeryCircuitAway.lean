module

public import MandelbrotArea.SurgeryCircuitPrefix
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
# A uniform bound away from centers for all incomplete tails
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

@[expose] public def fee (n : ℕ) :=
  128*(n+1:ℝ)^5*Real.exp (32*Real.sqrt (n+1))

public lemma fee_low (j : i ≤ n) : 2*(i+1:ℝ)^3 ≤ fee n := by
  have r : (i+1:ℝ)^3 ≤ (n+1:ℝ)^5 := (pow_le_pow_left₀ (by positivity)
    (show i+1 ≤ (n+1:ℝ) by exact_mod_cast Nat.add_le_add_right j 1) 3).trans
      (pow_le_pow_right₀ (by simp) (by decide))
  unfold fee
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  exact mul_le_mul (by norm_num) r (by positivity) (by norm_num)

public lemma fee_upper (n : ℕ) :
    Real.log (fee n) ≤ 170 * Real.sqrt (n+1) := by
  have u : 0 < (n+1:ℝ) := by positivity
  have w := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos u)
  rw [Real.log_sqrt u.le] at w
  have v := Real.sqrt_le_sqrt (show (1:ℝ) ≤ n+1 by simp)
  rw [Real.sqrt_one] at v
  rw [fee,Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  norm_num
  linarith only [w,v,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 128)]

public theorem away (V : ↑components) (v : z ∈ Renorm.disk)
    (l : 1/32 ≤ ‖z‖) (j : i ≤ n) :
    min 1 ‖dyn (Dirichlet.g V z) n‖ ≤ fee n * ‖dyn (Dirichlet.g V z) i‖ := by
  rcases le_total (period V : ℝ) (Real.sqrt (n+1)) with u|u
  · have k : ((n%period V:ℕ):ℝ) ≤ Real.sqrt (n+1) :=
      (show ((n%period V:ℕ):ℝ) ≤ (period V:ℝ) by exact_mod_cast (Nat.mod_lt n (period_pos V)).le).trans u
    have a := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (show (4:ℝ) ≤ 32 by norm_num)
      (n%period V)).trans (exp_power k)
    exact (prefix_bound V v j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left a (by positivity)) (norm_nonneg _))
  have q := mem_ball_zero_iff.mp v
  have t := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/32) l (n/period V)).trans
    ((pow_le_pow_of_le_one (norm_nonneg _) q.le
      (show i/period V ≤ n/period V from Nat.div_le_div_right j)).trans (cubic_interior V q i))
  rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at t
  have y : (i+1:ℝ)^3 ≤ 128*(n+1:ℝ)^5 := by
    have h := (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ i+1)
      (show i+1 ≤ (n+1:ℝ) by exact_mod_cast Nat.add_le_add_right j 1) 3).trans
      (pow_le_pow_right₀ (by simp) (by decide : (3:ℕ) ≤ 5))
    exact h.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  apply (min_le_left _ _).trans
  apply t.trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul y (exp_power (span n (period_pos V) u))
    (by positivity) (by positivity)) (norm_nonneg _)

end Circuit

end
end MandelbrotArea.Periods.Surgery
