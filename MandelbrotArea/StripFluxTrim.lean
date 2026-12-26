module

public import MandelbrotArea.StripFluxBasic

/-!
# Removing the part of a strip where the field vanishes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {s η : ℝ} {G : ℂ → ℂ}

/-- The discarded part lies inside an open band of zeros, including the cut line. -/
public theorem trim_low (p : ℝ) (h : s < η) (d : ∀ z ∈ band η, G z = 0) :
    (∫ z in window p (1/2), Faber.bar G z) = ∫ z in trimWindow p s, Faber.bar G z := by
  rw [← integral_indicator (window_meas p _), ← integral_indicator (trimWindow_meas p s)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases i : z ∈ window p (1/2)
  · rw [indicator_of_mem i]
    by_cases j : s < z.im
    · rw [indicator_of_mem (show z ∈ trimWindow p s from ⟨i,j⟩)]
    · rw [indicator_of_notMem (show z ∉ trimWindow p s from fun m ↦ j m.2)]
      have q : z ∈ band η := ⟨i.1.1,(le_of_not_gt j).trans_lt h⟩
      have e : G =ᶠ[𝓝 z] fun _ ↦ (0:ℂ) :=
        ((band_open η).eventually_mem q).mono d
      simp [Faber.bar,e.fderiv_eq]
  · rw [indicator_of_notMem i, indicator_of_notMem
      (show z ∉ trimWindow p s from fun m ↦ i m.1)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
