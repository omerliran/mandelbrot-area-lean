module

public import MandelbrotArea.NaturalBoundary
public import MandelbrotArea.Towers
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity

/-!
# The endpoint as a sum over directions

The limit at 1 can be recovered by summing the nonzero radial masses
on the circle. All summands in this expression are nonnegative.
-/

open Set Filter Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

/-- A direction with nonzero radial weight is on the unit circle. -/
public lemma atom_support : Function.support atom ⊆ {w : ℂ | ‖w‖ = 1} := by
  intro w hw
  by_contra ne
  have h (q : ℕ) : w^q ≠ -1 := by
    intro e
    have t := congrArg norm e
    rw [norm_pow,norm_neg,norm_one] at t
    exact ne ((pow_left_inj₀ (norm_nonneg w) zero_le_one (order_pos e).ne').mp
      (t.trans (one_pow _).symm))
  exact hw (by simp [atom,share,h])

/-- Defined from the extension alone. The limit exists at every point
of the unit circle, including the singular directions. -/
@[expose] public def radialMass (w : ℂ) : ℝ :=
  -(limUnder (𝓝[<] (1:ℝ)) (fun r ↦ ((1-r:ℝ):ℂ) * B (r*w))).re / 2

public theorem radialMass_eq {w : ℂ} (hw : ‖w‖ = 1) : radialMass w = atom w := by
  rw [radialMass,(radial_limit hw).limUnder_eq]
  simp

public theorem mass_total :
    (∑' w : {z : ℂ | ‖z‖ = 1}, radialMass w) = ∑' q, volume.real (layer q) := by
  have e (w : {z : ℂ | ‖z‖ = 1}) : radialMass w = atom w := radialMass_eq w.property
  simp only [e,tsum_subtype_eq_of_support_subset atom_support,atom_total]

public theorem endpoint_mass :
    Tendsto (fun x ↦ 2 * L x - 4 * L (x^2)) (𝓝[<] 1)
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, radialMass w)) := by
  rw [mass_total]
  exact lambert_endpoint

/-- The exact part of the grid limit not accounted for by the total
radial mass. -/
public theorem gap_mass :
    Tendsto gridGap atTop
      (𝓝 (volume.real M - ∑' w : {z : ℂ | ‖z‖ = 1}, radialMass w)) := by
  rw [mass_total,period_sum.tsum_eq,sub_sub_cancel]
  exact gap_converges

end
end MandelbrotArea.Periods
