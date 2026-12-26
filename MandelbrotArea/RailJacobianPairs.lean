module

public import MandelbrotArea.RailJacobianBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Bounding the area of intersecting rail pairs
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {K K' : Set ℝ} {F H f : ℂ → ℂ} {D : Set ℂ}

public theorem crossPairs_le (q : ∀ z ∈ rowBand K, ∀ w ∈ rowBand K', F z = H w →
    z ∈ D ∧ f z = w) :
    volume (crossPairs F H K K') ≤ volume (railCoordinates f '' D) := by
  rw [← Complex.volume_preserving_equiv_real_prod.map_eq, MeasurableEquiv.map_apply]
  apply measure_mono
  intro z hz
  obtain ⟨w, hw, eq⟩ := crossPairs_image q hz
  refine ⟨w, hw, ?_⟩
  rw [railCoordinates, show xy = Complex.measurableEquivRealProd.symm from xy_eq]
  exact (congrArg Complex.measurableEquivRealProd.symm eq).trans
    (Complex.measurableEquivRealProd.symm_apply_apply z)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
