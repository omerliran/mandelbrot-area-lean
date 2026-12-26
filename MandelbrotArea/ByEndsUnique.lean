module

public import MandelbrotArea.ByEndsProjection
public import MandelbrotArea.ByEndsHeight

/-!
# The class of a pair of lifted ends is independent of the cutoff
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {r : ℝ} {τ ξ : C(I,ℂ)}

public theorem AtSides.unique (h : AtSides X Y r τ) (k : AtSides X Y r ξ)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) (p : 0 < r) (q : r < 1/2) :
    Same S.marks τ ξ := by
  obtain ⟨i,j,l,u,c⟩ := h
  obtain ⟨i',j',l',u',c'⟩ := k
  rw [l'.unique l,u'.unique u] at c'
  exact (Layout.cap_projection a l u p q).same (q.trans (half_lt_self one_pos)).le c c'

public theorem ByEnds.unique (h : ByEnds X Y τ) (k : ByEnds X Y ξ)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    Same S.marks τ ξ := by
  obtain ⟨r,p,q,v⟩ := h
  obtain ⟨s,_,t,w⟩ := k
  exact (v.mono (le_max_left r s)).unique (w.mono (le_max_right r s)) a
    (p.trans_le (le_max_left r s)) (max_lt q t)

/-- Each admissible height gives a representative of the same marked class. -/
public theorem ByEnds.at_height (h : ByEnds X Y τ)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) (p : 0 < r) (q : r < 1/2) :
    AtSides X Y r τ := by
  obtain ⟨ξ,k⟩ := Layout.at_sides a X Y p q
  exact k.same ((k.byEnds p q).unique h a)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
