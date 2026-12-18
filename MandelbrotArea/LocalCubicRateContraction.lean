module

public import MandelbrotArea.LocalCubicRateLaps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Delayed returns bound the contraction accumulated by every short attracting cycle
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Surgery Surgery.Capture
variable {p : ℂ} {U : Set ℂ} {f : ℂ → ℂ}

public lemma choose (b : 1 ≤ B) (q n : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ B^(16*q) * θ^(n+1) = 1 := by
  let t := (B^(16*q))⁻¹
  have y : 0 < t := by unfold t; positivity
  refine ⟨t ^ (((n+1:ℕ):ℝ)⁻¹),Real.rpow_pos_of_pos y _,?_,?_⟩
  · apply Real.rpow_le_one y.le _ (by positivity)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ b)
  rw [Real.rpow_inv_natCast_pow y.le (Nat.succ_ne_zero n)]
  exact mul_inv_cancel₀ (by positivity)

public lemma accumulated (p : 0 < θ) (h : θ ≤ 1) (v : B^(16*q)*θ^(N+1) = 1)
    (k : N+1 ≤ 2*i) : B^(8*q)*θ^i ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (show 2 ≠ (0:ℕ) by decide) zero_le_one
  rw [one_pow,mul_pow,← pow_mul,← pow_mul,
    show 8*q*2 = 16*q by ring,Nat.mul_comm i]
  have b : 0 ≤ B^(16*q) := by rw [pow_mul]; exact pow_nonneg (by positivity) _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.le h k) b).trans_eq v

public lemma contraction (a : Large c p n g U)
    (s : 1 ≤ B*‖mulAt c p (n+1)‖) (b : 512 ≤ B)
    (u : 0 < q) (l : n+1 ≤ N+1) (j : Delayed c N q)
    (t : 0 < θ) (h : θ ≤ 1) (v : B^(16*q)*θ^(N+1) = 1) :
    θ^(n+1) ≤ ‖mulAt c p (n+1)‖ := by
  have r : 0 < B := by linarith only [b]
  have z : 0 < ‖mulAt c p (n+1)‖ := pos_of_mul_pos_right
    (one_pos.trans_le s) r.le
  rcases le_or_gt (N+1) (8*q*(n+1)) with e|e
  · have A := accumulated t h v (show N+1 ≤ 2*((n+1)*(8*q)) by
      rw [Nat.mul_comm (n+1)]; omega)
    rw [pow_mul θ,← mul_pow] at A
    have W : B*θ^(n+1) ≤ 1 := by
      by_contra! X
      exact A.not_gt (one_lt_pow₀ X (by positivity))
    exact le_of_mul_le_mul_left (W.trans s) r
  by_contra! y
  let m := (N+1)/(n+1)
  have f : 0 < m := Nat.div_pos l (Nat.succ_pos _)
  have k : N+1 ≤ 2*((n+1)*m) := by
    have T := Nat.lt_mul_div_succ (N+1) (Nat.succ_pos n)
    change N+1 < (n+1)*(m+1) at T
    rw [Nat.mul_add,Nat.mul_one] at T
    have J := Nat.le_mul_of_pos_right (n+1) f
    omega
  have Y := accumulated t h v k
  rw [pow_mul θ] at Y
  apply revisit a z u e.le _ j
  refine lt_of_lt_of_le ?_ Y
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (pow_le_pow_left₀ (by norm_num) b _)
    (pow_lt_pow_left₀ y z.le f.ne') (pow_nonneg z.le _) (by positivity)

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
