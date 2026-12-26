module

public import MandelbrotArea.RailSelectionBasic

/-!
# Disjointness of stopped rails at their initial points and in open time
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A : Layout Idx} {E : Passage A}
  {a b : ℝ} {G H : ℂ → ℂ} {Y Z : Set ℂ}

private theorem short_interior {u v : ℝ} {z : ℂ}
    (a₀ : a ∈ E.baseInterval) (b₀ : b ∈ E.baseInterval)
    (u₀ : u ≤ 1) (v₀ : v ≤ 1) (y₀ : MapsTo (E.foot G) E.baseInterval Y)
    (r : z ∈ E.shortRails G a b u v) (n : z ∉ Y) :
    z ∈ openRail (G ∘ E.start.chart) a ∪ openRail (G ∘ E.start.chart) b := by
  rcases r with ⟨t, i, rfl⟩ | ⟨t, i, rfl⟩
  · rcases i.1.eq_or_lt with e | e
    · subst t
      exact (n (y₀ a₀)).elim
    exact .inl ⟨t, ⟨e, i.2.trans_le u₀⟩, rfl⟩
  · rcases i.1.eq_or_lt with e | e
    · subst t
      exact (n (y₀ b₀)).elim
    exact .inr ⟨t, ⟨e, i.2.trans_le v₀⟩, rfl⟩

public theorem short_disjoint {E' : Passage A} {c d u v u' v' : ℝ}
    (a₀ : a ∈ E.baseInterval) (b₀ : b ∈ E.baseInterval)
    (c₀ : c ∈ E'.baseInterval) (d₀ : d ∈ E'.baseInterval)
    (u₀ : u ≤ 1) (v₀ : v ≤ 1) (u₁ : u' ≤ 1) (v₁ : v' ≤ 1)
    (y₀ : MapsTo (E.foot G) E.baseInterval Y)
    (z₀ : MapsTo (E'.foot H) E'.baseInterval Z)
    (p : Disjoint Y (E'.shortRails H c d u' v'))
    (q : Disjoint Z (E.shortRails G a b u v))
    (m : Disjoint (openRail (G ∘ E.start.chart) a ∪ openRail (G ∘ E.start.chart) b)
      (openRail (H ∘ E'.start.chart) c ∪ openRail (H ∘ E'.start.chart) d)) :
    Disjoint (E.shortRails G a b u v) (E'.shortRails H c d u' v') := by
  apply Set.disjoint_left.mpr
  intro z i j
  exact Set.disjoint_left.mp m
    (short_interior a₀ b₀ u₀ v₀ y₀ i (fun h => Set.disjoint_left.mp p h j))
    (short_interior c₀ d₀ u₁ v₁ z₀ j (fun h => Set.disjoint_left.mp q h i))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
