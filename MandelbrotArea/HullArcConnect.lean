module

public import MandelbrotArea.HullArcBasic

/-!
# Compactness and connectedness after removing a middle subarc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open Visits.Rescaling.Span

variable {D : Set ℂ} {a b α β : ℝ} {L : ℝ → ℂ}

public theorem aroundArc_connected (k : IsPreconnected D) (u : L a ∈ D) (v : L b ∈ D)
    (c : ContinuousOn L (Icc a b)) (l : a ≤ α) (m : α ≤ β) (r : β ≤ b) :
    IsPreconnected (aroundArc D L a α β b) := by
  have left := isPreconnected_Icc.image L (c.mono (Icc_subset_Icc le_rfl (m.trans r)))
  have right := isPreconnected_Icc.image L (c.mono (Icc_subset_Icc (l.trans m) le_rfl))
  have joined := k.union' ⟨L a, u, mem_image_of_mem L (left_mem_Icc.mpr l)⟩ left
  exact joined.union' ⟨L b, .inl v, mem_image_of_mem L (right_mem_Icc.mpr r)⟩ right

public theorem aroundArc_compact (k : IsCompact D) (c : ContinuousOn L (Icc a b))
    (l : a ≤ α) (m : α ≤ β) (r : β ≤ b) :
    IsCompact (aroundArc D L a α β b) := by
  have left := c.mono (Icc_subset_Icc le_rfl (m.trans r))
  have right := c.mono (Icc_subset_Icc (l.trans m) le_rfl)
  exact (k.union (isCompact_Icc.image_of_continuousOn left)).union
    (isCompact_Icc.image_of_continuousOn right)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
