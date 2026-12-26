module

public import MandelbrotArea.HullArcBasic

/-!
# Two tips and the closure of the region added by filling
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open Visits.Rescaling.Span

variable {A K : Set ℂ} {x y : ℂ}

public theorem two_tips (e : IsPreconnected ({x,y} : Set ℂ)) : x = y := by
  by_contra n
  obtain ⟨U,V,o,p,u,v,d⟩ := t2_separation n
  have s : ({x,y} : Set ℂ) ⊆ U ∪ V := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨.inl u,.inr v⟩
  obtain ⟨_,_,l,r⟩ := e U V o p s ⟨x,by simp,u⟩ ⟨y,by simp,v⟩
  exact disjoint_left.mp d l r

public theorem add_closure (k : IsCompact K) :
    K ∪ closure (addedRegion K) = Envelope.solid K := by
  refine Subset.antisymm (union_subset (Envelope.subset K)
    (closure_minimal sdiff_subset (Envelope.compact k).isClosed)) ?_
  intro z h
  by_cases i : z ∈ K
  · exact .inl i
  · exact .inr (subset_closure ⟨h,i⟩)

public theorem omit_closure (d : Disjoint A (closure (addedRegion K))) (W : Set ℂ) :
    A ∩ (W ∪ closure (addedRegion K)) = A ∩ W := by
  rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp d, union_empty]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
