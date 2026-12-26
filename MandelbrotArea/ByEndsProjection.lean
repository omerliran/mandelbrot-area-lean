module

public import MandelbrotArea.ByEndsBasic

/-!
# Capped representatives from two lifted ends

Each low band projects into a chart disk containing just the specified
mark. A chord between the bands supplies a middle for the two caps.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i j : Idx} {X Y : Side S} {r : ℝ}

public theorem Layout.cap_projection (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (l : X.atLabel i) (h : Y.atLabel j) (p : 0 < r) (q : r < 1/2) :
    CapProjection S.marks (S.pool i r) (S.pool j r) (S.chart i 0) (S.chart j 0)
      S.proj X Y r := by
  have cap (k : Idx) : ∃ f, CapChart S.marks (S.pool k r) (S.chart k 0) f := by
    obtain ⟨f,d,e⟩ := S.pool_chart k p q
    exact ⟨f,d,e,fun _ m => S.pool_mark a q.le m⟩
  exact ⟨cap i,cap j,S.cover.analytic.continuousOn,
    fun _ m => disjoint_left.mp S.avoids_marks (S.cover.into m),
    fun _ m => Side.in_pool l m,fun _ m => Side.in_pool h m⟩

public theorem Layout.at_sides (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (X Y : Side S) (p : 0 < r) (q : r < 1/2) : ∃ τ, AtSides X Y r τ := by
  obtain ⟨i,l⟩ : ∃ i, X.atLabel i := X.canonical
  obtain ⟨j,h⟩ : ∃ j, Y.atLabel j := Y.canonical
  obtain ⟨v,t⟩ := low_tips_exist X Y p
  obtain ⟨τ,w⟩ := (Layout.cap_projection a l h p q).has_witness t
  exact ⟨τ,i,j,l,h,w⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
