module

public import MandelbrotArea.RailSelectionBasic

/-!
# Choosing a row of small outer length
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {U : Set ℝ} {R : Set (ℝ × ℝ)}

public theorem light_row (p : volume R ≤ 48) (u : volume.real U = 10) :
    ∃ a ∈ U, volume {b : ℝ | (a,b) ∈ R} < 5 := by
  by_contra h
  let S := toMeasurable volume R
  have ms : MeasurableSet S := measurableSet_toMeasurable _ _
  have sub : U ⊆ {a : ℝ | 5 ≤ volume (Prod.mk a ⁻¹' S)} := by
    intro a ha
    have lo : 5 ≤ volume {b : ℝ | (a,b) ∈ R} := le_of_not_gt fun e ↦ h ⟨a, ha, e⟩
    exact lo.trans (measure_mono fun _ hb ↦ subset_toMeasurable volume R hb)
  have bound : 5 * volume U ≤ 48 := calc
    _ ≤ 5 * volume {a : ℝ | 5 ≤ volume (Prod.mk a ⁻¹' S)} :=
      mul_le_mul_of_nonneg_left (measure_mono sub) (by positivity)
    _ ≤ ∫⁻ a : ℝ, volume (Prod.mk a ⁻¹' S) :=
      mul_meas_ge_le_lintegral (measurable_measure_prodMk_left ms) _
    _ = volume S := (Measure.prod_apply (μ := volume) (ν := volume) ms).symm
    _ = volume R := measure_toMeasurable R
    _ ≤ 48 := p
  have bad := ENNReal.toReal_mono (by norm_num) bound
  rw [ENNReal.toReal_mul, ← measureReal_def, u] at bad
  norm_num at bad

end MandelbrotArea.Periods.Renorm.Coverage.Surface
