module

public import MandelbrotArea.CoverMetricBasic

/-!
# Schwarz–Pick contraction and invariance of the disk density
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {g : ℂ → ℂ} {z : ℂ}

public theorem disk_contract (a : AnalyticOnNhd ℂ g disk) (d : MapsTo g disk disk)
    (i : z ∈ disk) : diskDensity (g z) * ‖deriv g z‖ ≤ diskDensity z := by
  have h := (a.contDiffOn isOpen_ball.uniqueDiffOn).norm_deriv_le_div_of_mapsTo_unit_ball
    (d.mono_right ball_subset_closedBall) (mem_ball_zero_iff.mp i)
  rw [le_div_iff₀ (disk_gap i)] at h
  unfold diskDensity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (disk_gap (d i)) (disk_gap i), mul_assoc]
  exact mul_le_mul_of_nonneg_left h zero_le_two

public theorem disk_isometry (d : DiskMap g disk) (i : z ∈ disk) :
    diskDensity (g z) * ‖deriv g z‖ = diskDensity z := by
  refine le_antisymm (disk_contract d.analytic d.bij.mapsTo i) ?_
  let h := invFunOn g disk
  have inv : MapsTo h disk disk := fun _ j => (invFunOn_pos (d.bij.surjOn j)).1
  have back : h ∘ g =ᶠ[𝓝 z] id := by
    filter_upwards [open_disk.mem_nhds i] with w j
    exact d.bij.invOn_invFunOn.1 j
  have e := back.deriv_eq
  have j := d.bij.mapsTo i
  rw [deriv_comp _ (d.inverse _ j).differentiableAt (d.analytic _ i).differentiableAt,
    deriv_id] at e
  have c : diskDensity (h (g z)) * ‖deriv h (g z)‖ ≤ diskDensity (g z) :=
    disk_contract d.inverse inv j
  have b := mul_le_mul_of_nonneg_right c (norm_nonneg (deriv g z))
  have hz : h (g z) = z := back.self_of_nhds
  rwa [hz, mul_assoc, ← norm_mul, e, norm_one, mul_one] at b

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
