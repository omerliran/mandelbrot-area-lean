module

public import MandelbrotArea.SheetCountPath
public import MandelbrotArea.SheetCountLift

/-!
# Testing every accessible physical sheet with one radial cap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {i : Idx} {X : Side S} {r : ℝ}
  {m : ℕ} {x w : ℂ} {P : ℂ ≃ₜ ℂ}

/-- All sheets accessible from the chosen mark have values at the low
point among the tip values of a single path in the target pool. -/
public theorem sheet_test (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2) (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (a : ℂ) (j : ℕ) (l : X.atLabel i) (v : w ∈ X.lowBand r) :
    ∃ γ : C(I,ℂ), (∀ t, t ≠ 0 → γ t ∉ labels m x) ∧
      ∀ G, FromMark (P ∘ quad x)^[j] G X r a → G w ∈ tipValues x P j a γ := by
  obtain ⟨f,h,z⟩ := S.pool_chart i p q
  have chart : CapChart S.marks (S.pool i r) (S.chart i 0) f :=
    ⟨h,z,fun _ n => S.pool_mark d q.le n⟩
  have tip := Side.in_pool l v
  have miss : S.proj w ∉ S.marks := disjoint_left.mp S.avoids_marks (S.cover.into v.1)
  rw [e] at chart miss
  have ray := chart.ray_cap tip miss
  refine ⟨chart.ray tip,ray.miss,?_⟩
  intro G g
  obtain ⟨η,cap,t⟩ := g.reach l (q.trans (half_lt_self one_pos)).le v
  have mark := g.mark
  rw [e] at cap mark
  rw [← t]
  refine tipValues_of_cap cap chart mark ray ?_ c pos
  rw [t,g.sheet.over w v.1,chart.ray_tip]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
