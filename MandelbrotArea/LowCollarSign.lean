module

public import MandelbrotArea.LowCollarBasic

/-!
# A connected low band chooses one of two separated signs
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {K : Set ℂ} {f : ℂ → ℂ} {h : ℝ}

public theorem Approaches.sign (d : Approaches f (K ∪ (Neg.neg ⁻¹' K)))
    (a : IsCompact K) (i : Disjoint K (Neg.neg ⁻¹' K))
    (h₀ : 0 < h) (c : ContinuousOn f (band h)) :
    Approaches f K ∨ Approaches (fun z => -f z) K := by
  obtain ⟨U,V,u,v,s,t,e⟩ := normal_separation a.isClosed (a.isClosed.preimage continuous_neg) i
  refine or_iff_not_imp_left.mpr ?_
  intro bad B o b
  unfold Approaches at bad
  push Not at bad
  obtain ⟨A,p,q,n⟩ := bad
  obtain ⟨δ,r,m⟩ := d _ ((u.inter p).union (v.inter (o.preimage continuous_neg)))
    (union_subset_union (subset_inter s q) (subset_inter t (preimage_mono b)))
  have l := lt_min h₀ r
  have k := (band_connected l).isPreconnected.image f (c.mono (band_thin (min_le_left _ _)))
  have j := (m.mono_left (band_thin (min_le_right h δ))).image_subset
  rcases k.subset_or_subset (u.inter p) (v.inter (o.preimage continuous_neg))
      (e.mono inter_subset_left inter_subset_left) j with x | y
  · exact (n _ l (fun _ z => (x (mem_image_of_mem _ z)).2)).elim
  exact ⟨_,l,fun _ z => (y (mem_image_of_mem _ z)).2⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
