import KB.Residual
import Solution

open Set Filter MeasureTheory
open MandelbrotArea MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm MandelbrotArea.Periods.Renorm.Coverage

#check unbounded_satellite_coverage
#check unbounded_satellite_null
#check remaining_bounded_satellites
#check infinite_volume_eq_bounded_satellite
#check BoundedSatellite.geometry
#check infinite_volume_eq_frontier_bounded

#print axioms mandelbrot_locallyConnected
#print axioms unbounded_satellite_coverage
#print axioms unbounded_satellite_null
#print axioms remaining_bounded_satellites
#print axioms infinite_volume_eq_bounded_satellite
#print axioms BoundedSatellite.geometry
#print axioms Kurik.shifted_bush_geometry
#print axioms infinite_volume_eq_frontier_bounded

example : volume {c : ℂ | InfiniteReturns c} = 0 ↔
    volume {c : ℂ | ∃ (Q : ℕ → ℕ) (Y Z : ℕ → Set ℂ) (b : ℕ),
      SatelliteNest c Q Y Z ∧ ∀ j, Q (j+1) ≤ b * Q j} = 0 := by
  rw [infinite_volume_eq_bounded_satellite]
  rfl
