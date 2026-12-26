import KB.Consequences
import KB.MarkedCover
import KB.SwarmCoverage
import KB.InfiniteCoverage
import KB.RateParameter
import KB.RateAllLevels
import KB.Physical
import KB.RateSample
import KB.RateDustUniform
import KB.RateRigidity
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

#print axioms BoundedSatellite.physical
#print axioms uncovered_physical
#print axioms infinite_volume_eq_physical

open MandelbrotArea.Kurik.Rate

#print axioms phases_of_bounded_contact
#print axioms Phases.sample_of_no_records
#print axioms Phases.exists_observer_return_family
#print axioms Phases.phase_observer_inverse
#print axioms Phases.phase_forward_scaled
#print axioms Phases.ρ_active
#print axioms Phases.late_records
#print axioms Phases.scale_le
#print axioms Phases.exists_push_observer
#print axioms observer_normal_subseq
#print axioms false_of_small_loss_reflected
#print axioms exists_uniform_diskChain
#print axioms IsPushDefect.integral_loss_le_affine

#print axioms uncovered_exponential
#print axioms Phases.Landing.impossible
#print axioms Phases.hasRecords
#print axioms Phases.uniform_loss
#print axioms Phases.block_contraction
#print axioms Phases.exponential_radii

#print axioms Phases.all_levels_loss

#print axioms Phases.back_orbit
#print axioms Phases.BackOrbit.collision
#print axioms Phases.moving_small
#print axioms Phases.backward_to_forward
#print axioms Phases.chart_lipschitz
#print axioms Phases.from_zero
#print axioms Phases.shadow_depth
#print axioms Phases.reference
#print axioms Phases.no_shadow
#print axioms Phases.record_drop
#print axioms Phases.clusters
#print axioms Phases.Cluster.trap
#print axioms Phases.attracting_disks

#print axioms ScienceJournal.coverage
#print axioms ScienceJournal.infinite_returns_null
#print axioms ample_of_phases
#print axioms bounded_satellite_coverage
#print axioms infinite_returns_coverage
#print axioms infinite_returns_null

example : ∀ c : ℂ, MandelbrotArea.Periods.Renorm.InfiniteReturns c →
    MandelbrotArea.Periods.Ample c := infinite_returns_coverage

example : volume {c : ℂ | MandelbrotArea.Periods.Renorm.InfiniteReturns c} = 0 :=
  infinite_returns_null

#print axioms ScienceJournal.no_interior
#print axioms ScienceJournal.neutral_null
#print axioms ScienceJournal.nonrecurrent_null
#print axioms ScienceJournal.assemble
#print axioms ScienceJournal.Branches.project_null
#print axioms ScienceJournal.Branches.grid
#print axioms ScienceJournal.Branches.component_sum
#print axioms ScienceJournal.Branches.lambert_limit
#print axioms ScienceJournal.Branches.radial_sum
#print axioms MandelbrotArea.Periods.Renorm.Transfer.persistent
#print axioms MandelbrotArea.Periods.Renorm.Transfer.multiply
#print axioms MandelbrotArea.Periods.Renorm.Transfer.maximal_null
