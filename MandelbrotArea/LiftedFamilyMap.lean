module

public import MandelbrotArea.LiftedFamilyBasic

/-!
# A preconnected image stays inside the disk it meets
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {M Y : Set ℂ} {D : ℂ → Set ℂ} {z a : ℂ}

public theorem DiskLayer.stays (d : DiskLayer M D) (k : M.Finite)
    (c : IsPreconnected Y) (e : Y ⊆ ⋃ a ∈ M, D a)
    (v : a ∈ M) (z₀ : z ∈ Y) (h : z ∈ D a) :
    Y ⊆ D a := by
  let others := ⋃ b ∈ M \ {a}, D b
  have closed : IsClosed others :=
    (k.subset (sdiff_subset : M \ {a} ⊆ M)).isClosed_biUnion
      fun b hb => (d.pointed b hb.1).compact.isClosed
  have cover : Y ⊆ D a ∪ others := by
    intro y hy
    obtain ⟨b, hb, m⟩ := mem_iUnion₂.mp (e hy)
    by_cases q : b = a
    · exact .inl (q ▸ m)
    exact .inr (mem_iUnion₂.mpr ⟨b, ⟨hb, q⟩, m⟩)
  intro y hy
  by_contra miss
  obtain ⟨_, _, hit, rest⟩ := isPreconnected_closed_iff.mp c _ _
    (d.pointed a v).compact.isClosed closed cover ⟨z, z₀, h⟩ ⟨y, hy, (cover hy).resolve_left miss⟩
  obtain ⟨b, hb, m⟩ := mem_iUnion₂.mp rest
  exact hb.2 (d.unique hb.1 v m hit)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
