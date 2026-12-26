module

public import MandelbrotArea.IslandHullBasic

/-!
# Entry into the filled region along a connected prefix
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {W K T Y : Set ℂ} {z : ℂ}

public theorem accumulated_patch (k : IsCompact K)
    (h : z ∈ closure (addedRegion K))
    (r : ∀ᶠ w in 𝓝 z, w ∈ addedRegion K → w ∈ T)
    (a : Y ∈ 𝓝[T] z) (c : IsPreconnected Y) (u : Disjoint Y K) :
    Y ⊆ addedRegion K := by
  obtain ⟨w,i,t,y⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (r.and (mem_nhdsWithin_iff_eventually.mp a))).exists
  exact inside_of_connected k.isClosed c u (y (t i)) i.1

public theorem patch_prefix (k : IsCompact K) (b : Y ⊆ addedRegion K)
    (c : IsPreconnected W) (u : Disjoint W K) (a : (W ∩ Y).Nonempty) :
    W ⊆ addedRegion K := by
  obtain ⟨w,i,j⟩ := a
  exact inside_of_connected k.isClosed c u i (b j).1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
