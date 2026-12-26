module

public import MandelbrotArea.CoreColumnBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict rank comparisons outside an interval or above a short span
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {p q : ℝ} {w : ℂ}

/-- Outside the open radial interval, either the constant or the
quadratic term bounds the possible loss from the real part. -/
public theorem lead_outside (a : 0 < p) (b : p < q) (k : 0 < ‖w‖)
    (l : -2*w.re < ‖w‖) (r : ‖w‖ ∉ Ioo p q) :
    0 < ‖w‖^2 + 2*q*w.re + p*q := by
  have hq := a.trans b
  have loss := mul_lt_mul_of_pos_left l hq
  rcases le_or_gt ‖w‖ p with h | h
  · nlinarith only [loss, mul_le_mul_of_nonneg_left h hq.le, sq_nonneg ‖w‖]
  have u : q ≤ ‖w‖ := le_of_not_gt fun v => r ⟨h, v⟩
  nlinarith only [loss, mul_le_mul_of_nonneg_right u k.le, mul_pos a hq]

/-- For a span of length at most two, the rescaled outer radius is
at most the geometric mean of the two endpoint radii. -/
public theorem lead_height (a : 0 < p) (b : p < q) (k : 0 < ‖w‖)
    (l : -2*w.re < ‖w‖ * Real.exp (-π)) (r : reach p q ≤ 2) :
    0 < ‖w‖^2 + 2*q*w.re + p*q := by
  have hq := a.trans b
  have bound : q ≤ Real.exp (2*π) * p :=
    (div_le_iff₀ a).mp ((Real.log_le_iff_le_exp (div_pos hq a)).mp
      ((div_le_iff₀ Real.pi_pos).mp r))
  have scaled : q * Real.exp (-π) * Real.exp (-π) ≤ p := by
    rw [mul_assoc, ← Real.exp_add, show -π + -π = -(2*π) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm p]
    exact bound
  nlinarith only [mul_lt_mul_of_pos_left l hq, mul_le_mul_of_nonneg_left scaled hq.le,
    sq_nonneg (‖w‖ - q * Real.exp (-π)), mul_pos k (mul_pos hq (Real.exp_pos (-π)))]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
