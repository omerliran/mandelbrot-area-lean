module

public import MandelbrotArea.AnchoredBandBasic

/-!
# Open period windows and their area
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {z : ℂ}

public theorem Layout.window_open (B : Layout Idx) (i : Idx) : IsOpen (B.testWindow i) :=
  rowBand_open isOpen_Ioo

public theorem Layout.window_volume (B : Layout Idx) (i : Idx) :
    volume (B.testWindow i) ≠ ⊤ ∧ volume.real (B.testWindow i) = 2*B.width i := by
  have m : volume (B.testWindow i) = ENNReal.ofReal (2 * B.width i) := by
    rw [testWindow, rowBand_volume, Real.volume_Ioo, sub_neg_eq_add, two_mul]
  rw [Measure.real, m]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg zero_le_two (B.width_pos i).le)⟩

public theorem Layout.window_shift (B : Layout Idx) (i : Idx) (p₀ : z ∈ band 1) :
    ∃ k : ℤ, z + (k:ℂ)*(B.width i:ℂ) ∈ B.testWindow i := by
  obtain ⟨k, low, left, right⟩ := in_window (B.width_pos i) p₀
  exact ⟨k, low, (neg_neg_of_pos (B.width_pos i)).trans_le left, right⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
