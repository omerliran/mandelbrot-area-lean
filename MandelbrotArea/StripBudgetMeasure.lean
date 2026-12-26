module

public import MandelbrotArea.StripBudgetBasic

/-!
# Recovering flat strip area from the weighted measure

The Jacobian and its reciprocal are measurable after extension by zero.
They cancel on the accounting domain, even when its area is infinite.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal

variable {H : ℂ → ℂ} {D : Set ℂ}

public theorem StripMap.jac_meas (h : StripMap H) : Measurable (stripJac H) :=
  (h.reg.deriv.continuousOn.norm.pow 2).measurable_piecewise continuousOn_const
    (band_open 1).measurableSet

public theorem StripMap.weight_meas (h : StripMap H) : Measurable (stripWeight H) :=
  h.jac_meas.inv

public theorem StripMap.weight_integral (h : StripMap H)
    (m : MeasurableSet D) (l : D ⊆ band 1) :
    (∫⁻ z, ENNReal.ofReal (stripWeight H z) ∂stripMeasure H D) = volume D := by
  rw [stripMeasure,lintegral_withDensity_eq_lintegral_mul _ h.jac_meas.ennreal_ofReal
    h.weight_meas.ennreal_ofReal,← setLIntegral_one D]
  refine setLIntegral_congr_fun m fun z p ↦ ?_
  change ENNReal.ofReal (stripJac H z) * ENNReal.ofReal (stripWeight H z) = 1
  rw [mul_comm,← ENNReal.ofReal_mul (stripWeight_nonneg H z),h.cancel (l p),ENNReal.ofReal_one]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
