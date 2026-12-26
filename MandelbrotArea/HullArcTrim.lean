module

public import MandelbrotArea.HullArcBasic

/-!
# Connectedness after removing a piece disjoint from the filled region
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open Visits.Rescaling.Span

variable {A K W : Set ℂ}

public theorem trimmed_connected (k : IsCompact K) (w : IsCompact W) (e : IsPreconnected W)
    (a : A ∪ W = K) (d : Disjoint A (closure (addedRegion K))) :
    IsPreconnected (W ∪ closure (addedRegion K)) := by
  have closed : IsClosed (W ∪ closure (addedRegion K)) := w.isClosed.union isClosed_closure
  have sub : closure (addedRegion K) ⊆ Envelope.solid K :=
    closure_minimal sdiff_subset (Envelope.closed K)
  have edge : frontier (W ∪ closure (addedRegion K)) ⊆ W := by
    intro x hx
    rcases closed.frontier_subset hx with m | m
    · exact m
    have hit : x ∈ K := by
      by_contra n
      exact hx.2 (interior_maximal (subset_closure.trans subset_union_right)
        (addedRegion_open k) ⟨sub m,n⟩)
    rw [← a] at hit
    exact hit.resolve_left (fun h => disjoint_left.mp d h m)
  have con := ClusterPath.trim isPreconnected_univ closed e
    (fun _ h => ⟨mem_univ _,.inl h⟩) (fun _ h => edge h.2)
  simpa only [univ_inter] using con

end MandelbrotArea.Periods.Renorm.Coverage.Surface
