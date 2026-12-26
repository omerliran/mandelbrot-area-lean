module

public import MandelbrotArea.SingleTestBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith

/-!
# Flat area of a strip over an arbitrary real set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx}

public theorem strip_volume (J : Set ℝ) :
    volume {z : ℂ | z ∈ band 1 ∧ z.re ∈ J} = volume J := by
  have h : {z : ℂ | z ∈ band 1 ∧ z.re ∈ J} =
      Complex.measurableEquivRealProd ⁻¹' (J ×ˢ Ioo 0 1) := by
    ext z
    exact and_comm
  rw [h, ← MeasurableEquiv.map_apply, Complex.volume_preserving_equiv_real_prod.map_eq,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, mul_one]

public theorem Passage.test_volume (E : Passage S) :
    volume E.testBand ≠ ⊤ ∧ volume.real E.testBand = E.span + 2 := by
  have h : volume E.testBand = ENNReal.ofReal (E.hi + 1 - (E.lo - 1)) := by
    rw [testBand, strip_volume, Real.volume_Ioo]
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by linarith only [E.sorted]), E.span_log]
  exact ⟨ENNReal.ofReal_ne_top, by linarith⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
