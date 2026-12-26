module

public import MandelbrotArea.HoleLayoutBasic

/-!
# Removing a closed set with a preconnected surrounding region
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U V W : Set ℂ}

/-- If two open sets separate the remainder, adjoining the surrounding
neighborhood to either side forces both sets to meet its punctured part. -/
public theorem remove_closed (h : IsPreconnected U) (v : IsOpen V) (w : IsClosed W)
    (a : W ⊆ V) (b : V ⊆ U) (c : IsPreconnected (V \ W)) : IsPreconnected (U \ W) := by
  rintro A B o p cover ⟨x, ⟨xu, xw⟩, xa⟩ ⟨y, ⟨yu, yw⟩, yb⟩
  have full : U ⊆ (A \ W) ∪ (B \ W) ∪ V := by
    intro z zu
    by_cases zw : z ∈ W
    · exact .inr (a zw)
    exact .inl ((cover ⟨zu, zw⟩).imp (fun l => ⟨l, zw⟩) (fun r => ⟨r, zw⟩))
  obtain ⟨z, zu, ⟨za, zw⟩, j⟩ := h (A \ W) ((B \ W) ∪ V) (o.sdiff w)
    ((p.sdiff w).union v) (by rwa [← union_assoc]) ⟨x, xu, xa, xw⟩ ⟨y, yu, .inl ⟨yb, yw⟩⟩
  rcases j with ⟨zb, _⟩ | zv
  · exact ⟨z, ⟨zu, zw⟩, za, zb⟩
  obtain ⟨t, tu, l, ⟨tb, tw⟩⟩ := h ((A \ W) ∪ V) (B \ W) ((o.sdiff w).union v)
    (p.sdiff w) (by rwa [union_right_comm]) ⟨x, xu, .inl ⟨xa, xw⟩⟩ ⟨y, yu, yb, yw⟩
  rcases l with ⟨ta, _⟩ | tv
  · exact ⟨t, ⟨tu, tw⟩, ta, tb⟩
  obtain ⟨r, ⟨rv, rw⟩, ra, rb⟩ := c A B o p (fun _ i => cover ⟨b i.1, i.2⟩)
    ⟨z, ⟨zv, zw⟩, za⟩ ⟨t, ⟨tv, tw⟩, tb⟩
  exact ⟨r, ⟨b rv, rw⟩, ra, rb⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
