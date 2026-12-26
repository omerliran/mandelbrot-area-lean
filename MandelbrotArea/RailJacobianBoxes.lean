module

public import MandelbrotArea.RailJacobianBasic
import Mathlib.Tactic.NormNum

/-!
# Area budget and open domain for a pair of vertical bands
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {K K' : Set ℝ} {D Z : Set ℂ} {F H : ℂ → ℂ}

public theorem box_area_le (w₀ : volume K ≠ ⊤) (w₁ : volume K' ≠ ⊤)
    (v : volume.real K ≤ 24) (u : volume.real K' ≤ 24)
    (e : D ⊆ rowBand K) (l : Z ⊆ rowBand K') : volume D + volume Z ≤ 48 := by
  refine (add_le_add (measure_mono e) (measure_mono l)).trans ?_
  rw [rowBand_volume, rowBand_volume]
  have bound {T : Set ℝ} (w : volume T ≠ ⊤) (b : volume.real T ≤ 24) :
      volume T ≤ 24 := by
    apply (ENNReal.toReal_le_toReal w (by simp)).mp
    simpa [Measure.real] using b
  exact (add_le_add (bound w₀ v) (bound w₁ u)).trans (by norm_num)

public theorem paired_domain (o : IsOpen D)
    (p : ContinuousOn F D) (k : IsOpen (H '' Z)) :
    IsOpen (D ∩ F ⁻¹' (H '' Z)) :=
  p.isOpen_inter_preimage o k

end MandelbrotArea.Periods.Renorm.Coverage.Surface
