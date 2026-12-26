module

public import MandelbrotArea.DiskGapBasic

/-!
# Compact contact times and uniqueness of the disk at a contact
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {K M : Set ℂ} {D : ℂ → Set ℂ} {L : ℝ → ℂ} {α : ℝ}

public theorem DiskLayer.compact_hits (d : DiskLayer M D) (w : K ⊆ M) (t : K.Finite)
    (c : ContinuousOn L (Icc 0 1)) : IsCompact {s : ℝ | ∃ a ∈ K, DiskHit M D L s a} := by
  have closed : IsClosed (⋃ a ∈ K, D a) :=
    t.isClosed_biUnion fun a u => (d.pointed a (w u)).compact.isClosed
  have hits : {s : ℝ | ∃ a ∈ K, DiskHit M D L s a} =
      Icc 0 1 ∩ L ⁻¹' (⋃ a ∈ K, D a) := by
    ext s
    rw [mem_inter_iff, mem_preimage, mem_iUnion₂]
    constructor
    · rintro ⟨a, u, g⟩
      exact ⟨g.time, a, u, g.point⟩
    · rintro ⟨p, a, u, v⟩
      exact ⟨a, u, p, w u, v⟩
  rw [hits]
  exact isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc closed) inter_subset_left

public theorem DiskHit.unique (g : DiskHit M D L α a) (d : DiskLayer M D)
    (u : DiskHit M D L α b) : a = b :=
  d.unique g.mark u.mark g.point u.point

end MandelbrotArea.Periods.Renorm.Coverage.Surface
