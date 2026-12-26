module

public import MandelbrotArea.PhysicalGrowth
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear approximation on a small fraction of an injectivity disk

The derivative and the analytic secant slope have the same value at
the center. Physical growth controls both functions on the inner disk,
so Schwarz's lemma gives the same relative error for each.
-/

open Set Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {f : ℂ → ℂ} {x y : ℂ} {r : ℝ}

private lemma slope_schwarz {g : ℂ → ℂ} (rp : 0 < r)
    (a : AnalyticOnNhd ℂ g (ball x r))
    (b : ∀ z, 8 * dist z x < r → ‖g z‖ ≤ 2 * ‖g x‖)
    (small : 32 * dist y x ≤ r) :
    ‖g y - g x‖ ≤ 128 * dist y x / r * ‖g x‖ := by
  have sub : ball x (r/8) ⊆ ball x r := ball_subset_ball (by linarith only [rp])
  have maps : MapsTo g (ball x (r/8)) (closedBall (g x) (16 * ‖g x‖)) := by
    intro z hz
    have h := b z (by linarith only [mem_ball.mp hz])
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [h,norm_nonneg (g x)])
  have mem : y ∈ ball x (r/8) := mem_ball.mpr (by linarith only [rp,small])
  have t := Complex.dist_le_div_mul_dist_of_mapsTo_ball (a.differentiableOn.mono sub) maps mem
  rw [dist_eq_norm,div_div_eq_mul_div] at t
  exact t.trans_eq (by ring)

/-- Relative derivative error on the inner disk. -/
public theorem affine_deriv_bound (rp : 0 < r) (a : AnalyticOnNhd ℂ f (ball x r))
    (i : InjOn f (ball x r)) (small : 32 * dist y x ≤ r) :
    ‖deriv f y - deriv f x‖ ≤ 128 * dist y x / r * ‖deriv f x‖ :=
  slope_schwarz rp (fun z hz ↦ (a z hz).deriv)
    (fun _ h ↦ (Renorm.Visits.physical_growth a i h).2) small

/-- The error of the linear approximation is quadratic in the distance
to the center, with a uniform constant after rescaling. -/
public theorem affine_bound (rp : 0 < r) (a : AnalyticOnNhd ℂ f (ball x r))
    (i : InjOn f (ball x r)) (small : 32 * dist y x ≤ r) :
    ‖f y - f x - deriv f x * (y-x)‖ ≤ 128 * dist y x / r * ‖deriv f x‖ * dist y x := by
  have b (z) (h : 8 * dist z x < r) : ‖dslope f x z‖ ≤ 2 * ‖dslope f x x‖ := by
    by_cases eq : z = x
    · rw [eq]
      linarith only [norm_nonneg (dslope f x x)]
    rw [dslope_same,dslope_of_ne _ eq,slope_def_field,norm_div,← dist_eq_norm,
      ← dist_eq_norm,div_le_iff₀ (dist_pos.mpr eq)]
    exact (Renorm.Visits.physical_growth a i h).1.trans_eq (by ring)
  have t := slope_schwarz rp (fun z hz ↦ (a z hz).dslope) b small
  rw [dslope_same] at t
  have e := sub_smul_dslope f x y
  rw [smul_eq_mul,mul_comm] at e
  rw [← e,← sub_mul,norm_mul,← dist_eq_norm y x]
  exact mul_le_mul_of_nonneg_right t dist_nonneg

end
end MandelbrotArea.Periods.Stationary
