module

public import MandelbrotArea.IslandLocalBasic

/-!
# Compact intersections with a lifted island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {B K : Set ℂ} {P : ℂ → ℂ}

public theorem LocalIslands.compact (l : LocalIslands P B)
    (c : ContinuousOn P disk) (b : IsClosed B)
    (k : IsCompact K) (s : K ⊆ disk) (x : ℂ) :
    IsCompact (K ∩ islandAt P B x) := by
  have sub : K ∩ islandAt P B x ⊆ K ∩ P ⁻¹' B :=
    fun _ h => ⟨h.1, (islandAt_sub P B x h.2).2⟩
  have closed := (c.mono s).preimage_isClosed_of_isClosed k.isClosed b
  refine k.of_isClosed_subset (closure_subset_iff_isClosed.mp ?_) inter_subset_left
  intro z hz
  have m := closure_minimal sub closed hz
  have i : z ∈ overIsland P B := ⟨s m.1, m.2⟩
  obtain ⟨w, hw, near⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually (l.near i)).exists
  have eq := (islandAt_eq (near (sub hw).2)).symm.trans (islandAt_eq hw.2)
  exact ⟨m.1, eq ▸ islandAt_self i⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
