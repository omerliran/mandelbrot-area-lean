module

public import MandelbrotArea.WindowLengthBasic

/-!
# Area charged above the gaps of a period window
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {S : Layout Idx} {i : Idx}

public theorem Layout.flat_meas (m : MeasurableSet (S.gap i)) : MeasurableSet (S.flat i) :=
  above_meas m continuous_const

public theorem Layout.flat_cost (m : MeasurableSet (S.gap i)) :
    π^2 * volume.real (S.flat i) = π * Real.exp (-π) / 2 * volume.real (S.gap i) := by
  have sub : S.gap i ⊆ Icc (S.seam i) (S.seam i + S.width i) :=
    sdiff_subset.trans Ico_subset_Icc_self
  have b : volume (S.gap i) ≠ ⊤ :=
    ((measure_mono sub).trans_lt isCompact_Icc.measure_lt_top).ne
  have a : IntegrableOn (fun _ => gapHeight) (S.gap i) := integrableOn_const b
  rw [Layout.flat, above_area m b a (fun _ _ => gapHeight_pos.le),
    setIntegral_const, smul_eq_mul, pow_two, mul_comm _ gapHeight,
    ← mul_assoc, mul_assoc π π, gapHeight_id, mul_div_assoc']

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
