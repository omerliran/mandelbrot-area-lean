module

public import MandelbrotArea.OpenCollarBasic

/-!
# The preimage of an open collar consists of labeled low bands
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {i : Idx} {X : Side S} {r : ℝ} {z : ℂ}

public theorem Layout.pool_lift (S : Layout Idx) (i : Idx) (u : r ≤ 1/2) (m : z ∈ disk)
    (h : S.proj z ∈ S.pool i r) : ∃ X : Side S, X.atLabel i ∧ z ∈ X.lowBand r := by
  rcases h with k | ⟨w,a,e⟩
  · exact (disjoint_left.mp (S.misses i) k (S.cover.into m)).elim
  have b := band_thin (u.trans (half_lt_self one_pos).le) a
  have l := (S.side i).into b
  obtain ⟨g,d,v⟩ := S.cover.closed_transitive S.domain l m
    (e.symm.trans ((S.side i).cover b))
  refine ⟨_,(S.base_label i).move d,m,?_⟩
  rw [← v,(S.side i).move_height d l,(S.side i).placed b]
  exact a.2

public theorem Side.in_pool (h : X.atLabel i) (m : z ∈ X.lowBand r) :
    S.proj z ∈ S.pool i r := by
  obtain ⟨g,d,e⟩ := h
  have b := d.map.bij.mapsTo m.1
  have v : (S.side i).place (g z) ∈ band 1 := (S.side i).orient.to_band b
  have eq := X.move_height d m.1
  rw [show X.move d = S.side i from Side.arc_ext e] at eq
  refine .inr ⟨(S.side i).place (g z),⟨v.1,eq.trans_lt m.2⟩,?_⟩
  exact ((S.side i).cover v).trans
    ((congrArg S.proj ((S.side i).orient.inverse.1 b)).trans (d.over _ m.1))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
