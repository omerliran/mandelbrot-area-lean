module

public import MandelbrotArea.StripBudgetBasic
import Ray.Misc.Complex

/-!
# Bounding the area of a strip image with possible overlaps
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {H : ℂ → ℂ} {A D : Set ℂ}

/-- Restrict the ambient real derivative to the measured strip set.
The image bound allows multiple points over the same physical value. -/
public theorem StripMap.image_le (h : StripMap H) (m : MeasurableSet D)
    (l : D ⊆ band 1) (n : MeasurableSet A) :
    volume (H '' (D ∩ A)) ≤ stripMeasure H D A := by
  have u (z : ℂ) (i : z ∈ D ∩ A) : DifferentiableAt ℂ H z :=
    (h.reg z (l i.1)).differentiableAt
  have d (z : ℂ) (i : z ∈ D ∩ A) : HasFDerivWithinAt H (fderiv ℝ H z) (D ∩ A) z :=
    ((u z i).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume (m.inter n) d).trans_eq ?_
  rw [stripMeasure, withDensity_apply _ n, Measure.restrict_restrict n, inter_comm A D]
  apply setLIntegral_congr_fun (m.inter n)
  intro z i
  simp only [Complex.fderiv_det (u z i), abs_sq, stripJac_in H (l i.1)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
