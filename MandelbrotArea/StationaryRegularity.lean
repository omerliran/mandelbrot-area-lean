module

public import MandelbrotArea.StationaryZeroLimit
public import MandelbrotArea.StationaryTranslated
public import MandelbrotArea.SheetCoverage
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
# Uniform marked regularity and pointwise coverage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
/-- The Lie derivative vanishes in every limiting configuration.
The case split includes both possible fates of the principal parts,
and both types of limiting isometries. -/
public theorem Configuration.vanish {ι : Type} (L : Configuration ι) :
    ∀ z, L.S z = 0 := by
  by_cases z : L.d = 0
  · exact L.removable z
  by_cases tr : Focus.Translations L.A L.U
  · exact L.translated z tr
  exact L.finite (Focus.rotation_finite L.mu tr)

/-- Uniform exclusion of critical values in the open repelling
annulus. The same radius works for all complex quadratic parameters
and all exact periods. -/
public theorem uniform_regularity : ∃ R : ℝ, 1 < R ∧ Sheets.Regular R :=
  regular_of_product (fun L ↦ L.product L.vanish)

open NeutralCycle

/-- In particular every attracting component has diameter at most a
fixed multiple of its conformal radius. The same control locates the
centers associated with nearly neutral repelling cycles. -/
public theorem center_control :
    ∃ S D : ℝ, 1 < S ∧ 0 < D ∧
      (∀ (U : ↑components) (y : ℂ), y ∈ U.val →
        dist y (central U).val ≤ D * (1 / jac U)) ∧
      ∀ {c z : ℂ} {n : ℕ}, ExactMark c z (n+1) → 1 < ‖mulAt c z (n+1)‖ →
        ‖mulAt c z (n+1)‖ < S → ∃ U : ↑components, period U = n+1 ∧
          dist c (central U).val ≤ D * (1 / jac U) := by
  obtain ⟨_,one,h⟩ := uniform_regularity
  exact Sheets.control h one

open Renorm Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep

/-- A single absolute constant works for every parameter admitting
arbitrarily weak repelling cycles, with infinitely many witnesses. -/
public theorem components_of_weak :
    ∃ K : ℝ, 0 < K ∧ ∀ c : ℂ,
      (∀ η : ℝ, 0 < η → ∃ z q, NearlyNeutral.Cycle c z q η) →
      {U : ↑components | dist c (central U).val ^ 2 * π ≤ K * volume.real U.val}.Infinite := by
  obtain ⟨_,one,h⟩ := uniform_regularity
  exact Sheets.infinitely_many h one

public theorem ample_of_weak {c : ℂ}
    (cyc : ∀ η : ℝ, 0 < η → ∃ z q, NearlyNeutral.Cycle c z q η) : Ample c := by
  obtain ⟨_,one,h⟩ := uniform_regularity
  exact Sheets.of_weak h one cyc

/-- For infinite returns an alternative sufficient condition is a
fixed proportion of attracting disk at arbitrarily small scales. -/
public theorem ample_of_disks {c : ℂ} {k : ℝ}
    (s : InfiniteReturns c) (a : 0 < k)
    (v : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
      ∃ (U : ↑components) (y : ℂ), ball y (k*r) ⊆ U.val ∩ ball c r) : Ample c := by
  obtain ⟨_,one,h⟩ := uniform_regularity
  exact Sheets.of_disks h one s a v

end
end MandelbrotArea.Periods.Stationary
