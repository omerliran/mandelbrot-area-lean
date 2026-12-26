module

public import MandelbrotArea.StationaryDefectDisk
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local estimate for the displacement of a return

The relative change of the differential controls the derivative of the
displacement. On a sufficiently small disk the segment estimate from
its center then bounds the whole displacement.
-/

open Metric

namespace MandelbrotArea.Periods.Stationary

/-- At a regular point, factor the difference of the squared derivative
from one and bound the change of the coefficient separately. -/
public theorem derivative_estimate {q F : ℂ → ℂ} {z : ℂ} {c L : ℝ}
    (cp : 0 < c) (d : DifferentiableAt ℂ F z) (ne : q z ≠ 0)
    (floor : c ≤ ‖q (F z)‖) (top : ‖q z‖ ≤ L) (slope : 1 ≤ ‖deriv F z + 1‖)
    (diff : ‖q (F z) - q z‖ ≤ L * ‖F z - z‖) :
    ‖deriv (fun w ↦ F w - w) z‖ ≤ L/c * (‖F z - z‖ + ‖relative q F z‖) := by
  have eq : (deriv F z - 1) * (deriv F z + 1) * q (F z) =
      relative q F z * q z - (q (F z) - q z) := by
    rw [relative, sub_mul _ _ (q z), div_mul_cancel₀ _ ne, pull]
    ring
  rw [(d.hasDerivAt.fun_sub (hasDerivAt_id' z)).deriv, div_mul_eq_mul_div, le_div_iff₀ cp]
  calc
    _ ≤ ‖deriv F z - 1‖ * ‖deriv F z + 1‖ * ‖q (F z)‖ :=
      mul_le_mul (le_mul_of_one_le_right (norm_nonneg _) slope) floor cp.le (by positivity)
    _ = ‖relative q F z * q z - (q (F z) - q z)‖ := by rw [← eq, norm_mul, norm_mul]
    _ ≤ ‖relative q F z‖ * L + L * ‖F z - z‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ diff)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left top (norm_nonneg _)
    _ = _ := by ring

/-- Bound the maximum of the displacement by comparing it to the center
and absorbing the derivative contribution proportional to that maximum. -/
public theorem absorb {u φ : ℂ → ℂ} {y : ℂ} {r C H : ℝ}
    (cp : 0 < C) (rp : 0 < r) (tiny : r*C ≤ 1/2) (an : Differentiable ℂ u)
    (bound : ∀ z ∈ closedBall y r, ‖deriv u z‖ ≤ C*(‖u z‖ + ‖φ z‖))
    (small : ∀ z ∈ closedBall y r, ‖φ z‖ ≤ H) :
    ∀ z ∈ closedBall y r, ‖u z‖ ≤ 2 * ‖u y‖ + H := by
  have center : y ∈ closedBall y r := mem_closedBall_self rp.le
  obtain ⟨w, hw, peak⟩ := (isCompact_closedBall y r).exists_isMaxOn
    ⟨y, center⟩ an.continuous.norm.continuousOn
  have hn := (norm_nonneg _).trans (small w hw)
  have slope (x) (hx : x ∈ closedBall y r) : ‖deriv u x‖ ≤ C*(‖u w‖ + H) :=
    (bound x hx).trans (mul_le_mul_of_nonneg_left (add_le_add (peak hx) (small x hx)) cp.le)
  have step := (convex_closedBall y r).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ an x) slope center hw
  have radius : ‖w-y‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hw
  have move := step.trans (mul_le_mul_of_nonneg_left radius (by positivity))
  have half := mul_le_mul_of_nonneg_right tiny (add_nonneg (norm_nonneg (u w)) hn)
  have max : ‖u w‖ ≤ 2 * ‖u y‖ + H := by
    linarith only [norm_le_norm_sub_add (u w) (u y), move, half]
  exact fun _ hz ↦ (peak hz).trans max

end MandelbrotArea.Periods.Stationary
