module

public import MandelbrotArea.RailJacobianBasic

/-!
# Bounding image area by the source area and one injective image
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {D : Set ℂ} {H F : ℂ → ℂ}

public theorem area_le_pair (m : MeasurableSet D) (p : ∀ z ∈ D, DifferentiableAt ℝ H z)
    (q : ∀ z ∈ D, DifferentiableAt ℝ F z) (i : InjOn F D)
    (b : ∀ z ∈ D, |(fderiv ℝ H z).det| ≤ 1 + |(fderiv ℝ F z).det|) :
    volume (H '' D) ≤ volume D + volume (F '' D) := by
  have dH : ∀ z ∈ D, HasFDerivWithinAt H (fderiv ℝ H z) D z :=
    fun z hz => (p z hz).hasFDerivAt.hasFDerivWithinAt
  have dF : ∀ z ∈ D, HasFDerivWithinAt F (fderiv ℝ F z) D z :=
    fun z hz => (q z hz).hasFDerivAt.hasFDerivWithinAt
  calc
    volume (H '' D) ≤ ∫⁻ z in D, ENNReal.ofReal |(fderiv ℝ H z).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume m dH
    _ ≤ ∫⁻ z in D, 1 + ENNReal.ofReal |(fderiv ℝ F z).det| := by
      apply setLIntegral_mono' m
      intro z hz
      simpa only [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (b z hz)
    _ = volume D + volume (F '' D) := by
      rw [lintegral_add_left measurable_const, setLIntegral_one,
        lintegral_abs_det_fderiv_eq_addHaar_image volume m dF i]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
