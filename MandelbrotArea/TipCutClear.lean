module

public import MandelbrotArea.TipCutBasic

/-!
# Clearing a square while preserving both end neighborhoods
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V O : Set ℂ} {η ξ : C(I,ℂ)} {F : I × I → ℂ}

/-- Clear the compact image of the square, fixing both prescribed paths. -/
public theorem TipSquare.clear (h : TipSquare Mᶜ U V η ξ F)
    (a : ∀ t, η t ∈ O) (b : ∀ t, ξ t ∈ O)
    (k : ∀ K L : Set ℂ, IsCompact K → Disjoint K M → IsCompact L → L ⊆ O →
      ∃ f : ℂ → ℂ, Continuous f ∧ EqOn f id L ∧ MapsTo f K O ∧ MapsTo f U U ∧ MapsTo f V V) :
    ∃ G, TipSquare O U V η ξ G := by
  have miss : Disjoint (range F) M := by
    apply disjoint_left.mpr
    rintro _ ⟨q,rfl⟩
    exact h.inside q
  obtain ⟨f,c,w,d,l,r⟩ := k _ _ (isCompact_range h.cont) miss
    ((isCompact_range η.continuous).union (isCompact_range ξ.continuous))
    (union_subset (range_subset_iff.mpr a) (range_subset_iff.mpr b))
  refine ⟨f ∘ F,c.comp h.cont,?_,?_,fun u => l (h.first u),fun u => r (h.last u),
    fun q => d (mem_range_self q)⟩
  · exact fun t => (congrArg f (h.start t)).trans (w (Or.inl (mem_range_self t)))
  · exact fun t => (congrArg f (h.finish t)).trans (w (Or.inr (mem_range_self t)))

public theorem TipSquare.pool {Idx : Type} [Fintype Idx] {S : Layout Idx} {i j : Idx} {r : ℝ}
    (h : TipSquare S.marksᶜ (S.pool i r) (S.pool j r) η ξ F)
    (a : ∀ t, η t ∈ S.region) (b : ∀ t, ξ t ∈ S.region)
    (e : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) (p : 0 < r) (q : r ≤ 1/2) :
    ∃ G, TipSquare S.region (S.pool i r) (S.pool j r) η ξ G := by
  refine h.clear a b ?_
  intro K L k m l v
  obtain ⟨f,c,w,d,n⟩ := S.pool_clear e p q k m l v
  exact ⟨f,c,w,d,n i,n j⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
