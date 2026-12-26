module

public import MandelbrotArea.IslandLocalBasic

/-!
# Density and connectedness of the interior of a closed chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {C : ℂ → ℂ} {B : Set ℂ}

public theorem ClosedChart.dense_inside (d : ClosedChart C B) :
    B ⊆ closure (interior B) := by
  have h := d.reg.continuousOn
  rw [← d.inside, ← d.image, disk]
  rw [← closure_ball _ one_ne_zero] at h ⊢
  exact h.image_closure

public theorem ClosedChart.connected_inside (d : ClosedChart C B) :
    IsConnected (interior B) := by
  rw [← d.inside, disk]
  exact (isConnected_ball zero_lt_one).image C (d.reg.continuousOn.mono ball_subset_closedBall)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
