module

public import MandelbrotArea.TipTraceSets
public import MandelbrotArea.TipTraceCompare

/-!
# A clearance preserving both end neighborhoods and marked path classes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {r : ℝ} {K L : Set ℂ}

/-- Clear the full trace of a first motion while fixing its final image.
Both comparisons of a tip track then share the same final path. -/
public theorem Layout.track_clear [Fintype Idx] (S : Layout Idx)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r ≤ 1/2) (k : IsCompact K) (m : Disjoint K S.marks)
    (l : IsCompact L) (v : L ⊆ S.region) : ∃ f, TipClearance S K L r f := by
  obtain ⟨A,h⟩ := S.clear_trace a k m l v
  obtain ⟨c,d,u,w⟩ := h.trace_data k l v
  obtain ⟨f,b,e,g,n⟩ := S.pool_clear a p q c d u w
  refine ⟨f,b,e.mono subset_union_left,g.mono_left h.trace_subset,n,?_⟩
  intro γ η
  exact h.same_track b e g

end MandelbrotArea.Periods.Renorm.Coverage.Surface
