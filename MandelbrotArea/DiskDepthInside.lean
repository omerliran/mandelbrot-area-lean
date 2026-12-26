module

public import MandelbrotArea.DiskDepthBasic

/-!
# Isolating one marked disk in a layer
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a z : ℂ} {D : ℂ → Set ℂ} {M : Set ℂ}

public theorem DiskLayer.isolated (d : DiskLayer M D) (v : a ∈ M) :
    D a ∩ M = {a} := by
  ext b
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨k, t⟩
    exact d.unique t v (interior_subset (d.pointed b t).interior) k
  · rintro rfl
    exact ⟨interior_subset (d.pointed _ v).interior, v⟩

public theorem DiskLayer.interior_union (d : DiskLayer M D) (f : M.Finite)
    (v : a ∈ M) (k : z ∈ D a) :
    z ∈ interior (⋃ b ∈ M, D b) ↔ z ∈ interior (D a) := by
  let U := ⋃ b ∈ M \ {a}, D b
  have closed : IsClosed U :=
    (f.subset (sdiff_subset : M \ {a} ⊆ M)).isClosed_biUnion
      fun b t => (d.pointed b t.1).compact.isClosed
  have outside : z ∈ Uᶜ := by
    intro h
    obtain ⟨b, t, r⟩ := mem_iUnion₂.mp h
    exact t.2 (d.unique t.1 v r k)
  constructor
  · intro h
    refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (inter_mem (mem_interior_iff_mem_nhds.mp h) (closed.isOpen_compl.mem_nhds outside)) ?_)
    rintro y ⟨hy, hu⟩
    obtain ⟨b, t, r⟩ := mem_iUnion₂.mp hy
    by_cases e : b = a
    · exact e ▸ r
    · exact (hu (mem_iUnion₂.mpr ⟨b, ⟨t, e⟩, r⟩)).elim
  · intro h
    exact interior_mono (fun _ r => mem_iUnion₂.mpr ⟨a, v, r⟩) h

end MandelbrotArea.Periods.Renorm.Coverage.Surface
