module

public import MandelbrotArea.DiskVisitBasic

/-!
# First contact with a selected family of disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {b : ℂ} {M K : Set ℂ} {D : ℂ → Set ℂ} {L : ℝ → ℂ} {α β : ℝ}

public theorem DiskLayer.first_in (d : DiskLayer M D) (k : M.Finite)
    (cL : ContinuousOn L (Icc 0 1)) (w : K ⊆ M) (r : α ≤ β)
    (t : DiskHit M D L β b) (v : b ∈ K) :
    ∃ β₁ y, β₁ ∈ Icc α β ∧ DiskHit M D L β₁ y ∧ y ∈ K ∧
      ∀ t ∈ Ico α β₁, ∀ z ∈ K, ¬ DiskHit M D L t z := by
  have hits := d.compact_hits w (k.subset w) cL
  obtain ⟨β₁, ⟨p, y, hy, u⟩, least⟩ :=
    (isCompact_Icc.inter_right hits.isClosed).exists_isLeast
      ⟨β, right_mem_Icc.mpr r, b, v, t⟩
  refine ⟨β₁, y, p, u, hy, ?_⟩
  intro s hs z hz hit
  exact hs.2.not_ge (least ⟨⟨hs.1, hs.2.le.trans p.2⟩, z, hz, hit⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
