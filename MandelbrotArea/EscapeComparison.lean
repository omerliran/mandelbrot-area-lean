module

public import MandelbrotArea.RootProportion
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform lower estimate at the escaping point
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

public lemma grow (h : ‖z‖ ≤ 3) (u : 8 ≤ ‖x‖) :
    2 * ‖x‖ ≤ ‖quad z x‖ := by
  have d := norm_sub_norm_le (x^2) (-z)
  rw [sub_neg_eq_add,norm_pow,norm_neg] at d
  rw [quad]
  nlinarith

public theorem dominates (h : ‖z‖ ≤ 3) (b : 16 ≤ ‖critical n z‖) (p : k ≤ n) :
    2 * ‖point z 0 k‖ ≤ ‖critical n z‖ := by
  rcases le_or_gt ‖point z 0 k‖ 8 with e|e
  · linarith
  clear b
  induction n, p using Nat.le_induction with
  | base =>
    rw [← zero_start,iterate_succ_apply']
    exact grow h e.le
  | succ n _ ih =>
    rw [show critical (n+1) z = quad z (critical n z) from rfl]
    exact ih.trans ((le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
      (grow h (by linarith)))

public theorem escape (h : ‖z‖ ≤ 3) (e : z ∉ M) :
    ∃ m : ℕ, ∀ n k : ℕ, k ≤ n+m → Real.exp (2^n) ≤ ‖equation (n+m) k z‖ := by
  obtain ⟨m,y⟩ := ((escape_large e).eventually (eventually_ge_atTop 16)).exists
  refine ⟨m,fun n k l ↦ ?_⟩
  have u := lower_escaped h y n
  have d := dominates h (by
    linarith [le_self_pow₀ (by norm_num : (1:ℝ) ≤ 8) (by positivity : (2^n:ℕ) ≠ 0)]) l
  have s := norm_sub_norm_le (critical (n+m) z) (-point z 0 k)
  rw [sub_neg_eq_add,norm_neg] at s
  have w : Real.exp (2^n) ≤ (8:ℝ)^(2^n:ℕ) := by
    rw [show (2:ℝ)^n = (↑(2^n:ℕ):ℝ)*1 by push_cast; ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  rw [equation]
  linarith

end
end MandelbrotArea.Periods.CenterCount
