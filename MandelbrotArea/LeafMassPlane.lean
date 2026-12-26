module

public import MandelbrotArea.LeafMassBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Planar measure of a leaf rectangle in real coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {W : ℂ → ℝ}

public theorem Passage.plane_pull (E : Passage S) (p : IntegrableOn W E.rectangle) :
    Integrable (W ∘ xy) ((volume.restrict E.middle).prod (volume.restrict (Ioo (0:ℝ) 1))) ∧
    (∫ q, W (xy q) ∂(volume.restrict E.middle).prod (volume.restrict (Ioo (0:ℝ) 1))) =
      ∫ z in E.rectangle, W z := by
  have pre : Complex.measurableEquivRealProd.symm ⁻¹' E.rectangle =
      E.middle ×ˢ Ioo (0:ℝ) 1 := by
    ext q
    exact and_comm
  have mp := (Complex.volume_preserving_equiv_real_prod.symm
    Complex.measurableEquivRealProd).restrict_preimage E.rectangle_meas
  rw [pre, Measure.volume_eq_prod, ← Measure.prod_restrict] at mp
  rw [show xy = Complex.measurableEquivRealProd.symm from xy_eq]
  exact ⟨mp.integrable_comp_of_integrable p, mp.integral_comp' W⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
