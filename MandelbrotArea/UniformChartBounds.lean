module

public import MandelbrotArea.StationaryRegularity
public import MandelbrotArea.SheetShape
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common bounds for the inverse multiplier and its derivative

The same radii and the same constant work for all attracting components.
The extension may fold outside the unit disk.
-/

open Set Metric

namespace MandelbrotArea.Periods.Sheets

/-- Every inverse multiplier extends to a common disk, with displacement
and derivative bounded on a smaller closed disk of radius greater than one.
The scale is the conformal radius of the component at its center. -/
public theorem uniform_chart_bounds :
    ∃ T S C : ℝ, 1 < S ∧ S < T ∧ 0 < C ∧
      ∀ U : ↑components, ∃ F : ℂ → ℂ, Sheet U T F ∧
        ∀ w : ℂ, ‖w‖ ≤ S →
          ‖F w - (central U).val‖ + ‖deriv F w‖ ≤ C * ‖deriv (Dirichlet.g U) 0‖ := by
  obtain ⟨R, one, reg⟩ := Stationary.uniform_regularity
  obtain ⟨L, large, omitDisk⟩ := omission
  let T := min (min R 2) L
  have lo : 1 < T := lt_min (lt_min one (by norm_num)) large
  have hi : T ≤ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have le : T ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨D, pos, bound⟩ := growth lo hi
  let r := (1 + T) / 2
  let S := (1 + r) / 2
  have hr : r < T := by unfold r; linarith
  have hs : 1 < S := by unfold S r; linarith
  have gap : S < r := by unfold S r; linarith
  have dp := sub_pos.mpr gap
  refine ⟨T, S, D + D / (r-S), hs, gap.trans hr, by positivity, ?_⟩
  intro U
  obtain ⟨F, sheet⟩ := extend (reg.mono le) lo hi U
  refine ⟨F, sheet, ?_⟩
  have scale : 1 / jac U = ‖deriv (Dirichlet.g U) 0‖ :=
    (div_eq_iff (jac_pos U).ne').2 (by rw [mul_comm, Perturbation.Atlas.deriv_id])
  have size (z : ℂ) (hz : ‖z‖ ≤ r) :
      ‖F z - (central U).val‖ ≤ D * ‖deriv (Dirichlet.g U) 0‖ := by
    rw [← dist_eq_norm, ← scale]
    exact bound sheet (omitDisk (min_le_right _ _) sheet) z hz
  intro w hw
  have inside : closedBall w (r-S) ⊆ closedBall (0:ℂ) r := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    have t := dist_triangle z w 0
    rw [dist_zero_right, dist_zero_right] at t
    linarith only [t, hw, mem_closedBall.mp hz]
  have sub := inside.trans (closedBall_subset_ball hr)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le dp
    (f := fun z ↦ F z - (central U).val)
    ((sheet.analytic.differentiableOn.sub_const _).diffContOnCl_ball sub)
    (fun z hz ↦ size z (mem_closedBall_zero_iff.mp (inside (sphere_subset_closedBall hz))))
  rw [deriv_sub_const] at h
  exact (add_le_add (size w (hw.trans gap.le)) h).trans_eq (by ring)

end MandelbrotArea.Periods.Sheets
