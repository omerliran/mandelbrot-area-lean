module

public import MandelbrotArea.StripAnchorBasic

/-!
# A low strip inside the enlarged chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {V : Set ℂ} {R : ℝ}

public theorem Layout.strip_room (S : Layout Idx) (i : Idx) (k : V.Finite)
    (b₀ : S.island i ⊆ ball (0:ℂ) R) (m : V ∩ S.island i ⊆ interior (S.island i)) :
    ∃ r δ, StripRoom S i V R r δ := by
  obtain ⟨r, g⟩ := (S.closedChart i).grown k b₀ m
  obtain ⟨δ, p, low⟩ := S.approaches i _ g.image_open g.contains
  exact ⟨r, min δ 1, g, lt_min p one_pos, min_le_right _ _,
    low.mono_left (band_thin (min_le_left _ _))⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
