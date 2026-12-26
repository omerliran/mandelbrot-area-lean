module

public import MandelbrotArea.VisitChangeBasic

/-!
# Compact contact times for a lifted island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P : ℂ → ℂ} {U Y : Set ℂ}
  {L : ℝ → ℂ} {α β : ℝ}

public theorem PuncturedLayout.times (q₀ : PuncturedLayout B U P)
    (y₀ : Y ∈ B.lifted P)
    (c : ContinuousOn L (Icc α β)) (e : MapsTo L (Icc α β) disk) :
    IsCompact (timesOn L Y α β) := by
  have k := q₀.inter_compact y₀ (isCompact_Icc.image_of_continuousOn c) e.image_subset
  have eq : timesOn L Y α β = Icc α β ∩ L ⁻¹' (L '' Icc α β ∩ Y) := by
    ext t
    exact ⟨fun h ↦ ⟨h.1, mem_image_of_mem L h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  rw [eq]
  exact isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc k.isClosed) inter_subset_left

end MandelbrotArea.Periods.Renorm.Coverage.Surface
