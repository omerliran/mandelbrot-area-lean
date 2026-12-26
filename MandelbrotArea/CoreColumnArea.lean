module

public import MandelbrotArea.CoreColumnBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Area of a strip region above a measurable base
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {V : Set ℝ} {h : ℝ → ℝ}

private theorem above_eq (V : Set ℝ) (h : ℝ → ℝ) :
    above V h = Complex.measurableEquivRealProd ⁻¹'
      regionBetween (fun _ => 1/2) (fun x => 1/2 + h x) V := rfl

public theorem above_meas (m : MeasurableSet V) (a : Continuous h) :
    MeasurableSet (above V h) := by
  rw [above_eq]
  exact Complex.measurableEquivRealProd.measurable
    (measurableSet_regionBetween measurable_const (measurable_const.add a.measurable) m)

public theorem above_area (m : MeasurableSet V) (b : volume V ≠ ⊤)
    (a : IntegrableOn h V) (c : ∀ x ∈ V, 0 ≤ h x) :
    volume.real (above V h) = ∫ x in V, h x := by
  have low : IntegrableOn (fun _ => (1/2:ℝ)) V := integrableOn_const b
  have high : IntegrableOn (fun x => 1/2 + h x) V := low.add a
  have diff : (fun x => 1/2 + h x) - (fun _ => (1/2:ℝ)) = h := by
    funext x
    exact add_sub_cancel_left _ _
  rw [measureReal_def, above_eq, ← MeasurableEquiv.map_apply,
    Complex.volume_preserving_equiv_real_prod.map_eq, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral low high m (fun x i => le_add_of_nonneg_right (c x i)),
    diff, ENNReal.toReal_ofReal (setIntegral_nonneg m c)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
