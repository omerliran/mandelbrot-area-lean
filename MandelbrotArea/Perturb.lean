module

public import MandelbrotArea.DiskZero
public import MandelbrotArea.AreaDisks
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orbit-based estimates for a whole parameter disk

All right-hand sides are obtained at its midpoint a. The linear part
of the parameter perturbation is propagated as a complex number, so
cancellation in the parameter derivative is retained.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Return
noncomputable section

/-- The error in the approximation by the linear part. -/
@[expose] public def err (a : ℂ) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 2*‖critical n a‖*err a r n + (‖deriv (critical n) a‖*r+err a r n)^2

@[expose] public def change (a : ℂ) (r : ℝ) (n : ℕ) : ℝ :=
  ‖deriv (critical n) a‖*r + err a r n

/-- Bound on variation of the parameter derivative. -/
@[expose] public def variation (a : ℂ) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 2*‖critical n a‖*variation a r n +
      2*change a r n*(‖deriv (critical n) a‖ + variation a r n)

/-- Bound on the full dynamical derivative. -/
@[expose] public def growth (a : ℂ) (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 2*(‖critical n a‖+change a r n)*growth a r n

@[expose] public def steep (a : ℂ) (r : ℝ) (n : ℕ) : ℝ :=
  2*growth a r n*(‖deriv (critical n) a‖ + variation a r n)

variable {a w : ℂ} {r : ℝ} {n : ℕ}

public lemma change_bound (h : dist w a ≤ r)
    (e : ‖critical n w - critical n a - deriv (critical n) a * (w-a)‖ ≤ err a r n) :
    ‖critical n w - critical n a‖ ≤ change a r n := by
  have t := norm_sub_norm_le (critical n w - critical n a) (deriv (critical n) a * (w-a))
  rw [norm_mul,← dist_eq_norm w a] at t
  unfold change
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (deriv (critical n) a))]

public theorem error_bound (h : dist w a ≤ r) (n : ℕ) :
    ‖critical n w - critical n a - deriv (critical n) a * (w-a)‖ ≤ err a r n := by
  induction n with
  | zero => simp [critical,err]
  | succ n ih =>
    have t := change_bound h ih
    rw [err,param_succ]
    have e : critical (n+1) w - critical (n+1) a -
        (2 * critical n a * deriv (critical n) a + 1)*(w-a) =
        2*critical n a*(critical n w - critical n a - deriv (critical n) a*(w-a)) +
          (critical n w - critical n a)^2 := by
      rw [critical]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,norm_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) t _)

public lemma movement (h : dist w a ≤ r) (n : ℕ) :
    ‖critical n w - critical n a‖ ≤ change a r n :=
  change_bound h (error_bound h n)

public lemma derivative_bound (e : ‖deriv (critical n) w - deriv (critical n) a‖ ≤ variation a r n) :
    ‖deriv (critical n) w‖ ≤ ‖deriv (critical n) a‖ + variation a r n :=
  by linarith [norm_sub_norm_le (deriv (critical n) w) (deriv (critical n) a)]

public theorem variation_bound (h : dist w a ≤ r) (n : ℕ) :
    ‖deriv (critical n) w - deriv (critical n) a‖ ≤ variation a r n := by
  induction n with
  | zero => simp [critical,variation]
  | succ n ih =>
    have t := movement h n
    have u := derivative_bound ih
    rw [variation,param_succ,param_succ]
    rw [show 2*critical n w*deriv (critical n) w + 1 -
        (2*critical n a*deriv (critical n) a + 1) =
        2*critical n a*(deriv (critical n) w-deriv (critical n) a) +
        2*(critical n w-critical n a)*deriv (critical n) w by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num)) u (norm_nonneg _)
        (mul_nonneg (by norm_num) ((norm_nonneg _).trans t)))

public theorem growth_bound (h : dist w a ≤ r) (n : ℕ) : ‖dyn w n‖ ≤ growth a r n := by
  induction n with
  | zero => simp [growth,dyn,orbit]
  | succ n ih =>
    rw [dyn_succ,growth,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    have t : ‖critical n w‖ ≤ ‖critical n a‖ + change a r n := by
      linarith [norm_sub_norm_le (critical n w) (critical n a),movement h n]
    exact mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num)) ih (norm_nonneg _)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans t))

public theorem steep_bound (h : dist w a ≤ r) (n : ℕ) :
    ‖centerDerivative w n‖ ≤ steep a r n := by
  rw [steep,centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  have g := growth_bound h n
  exact mul_le_mul (mul_le_mul_of_nonneg_left g (by norm_num))
    (derivative_bound (variation_bound h n)) (norm_nonneg _)
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans g))

end
end MandelbrotArea.Periods.Return
