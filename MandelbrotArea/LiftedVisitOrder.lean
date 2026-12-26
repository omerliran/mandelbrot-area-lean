module

public import MandelbrotArea.LiftedVisitBasic

/-!
# Bounding a finite family of visits by its two extremes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {b : ℕ}

public theorem between_bound {X : Type} {L : ℝ → Set X} {V : Set ℝ}
    (c : ∀ s ∈ V, (L s).Finite ∧ (L s).ncard ≤ b)
    (h : ∀ α ∈ V, ∀ β ∈ V, ∀ s ∈ V, s ∈ Ioo α β → L s ⊆ L α ∪ L β)
    (k : V.Finite) : (⋃ s ∈ V, L s).Finite ∧ (⋃ s ∈ V, L s).ncard ≤ 2*b := by
  rcases V.eq_empty_or_nonempty with e | e
  · subst V
    simp
  obtain ⟨α,i,l⟩ := k.isCompact.exists_isLeast e
  obtain ⟨β,j,r⟩ := k.isCompact.exists_isGreatest e
  have sub : (⋃ s ∈ V, L s) ⊆ L α ∪ L β := by
    refine iUnion₂_subset fun s v => ?_
    rcases (l v).eq_or_lt with eq | u
    · rw [← eq]
      exact subset_union_left
    rcases (r v).eq_or_lt with eq | w
    · rw [eq]
      exact subset_union_right
    exact h α i β j s v ⟨u,w⟩
  have fin := (c α i).1.union (c β j).1
  refine ⟨fin.subset sub,(ncard_le_ncard sub fin).trans ((ncard_union_le _ _).trans ?_)⟩
  rw [two_mul]
  exact Nat.add_le_add (c α i).2 (c β j).2

end MandelbrotArea.Periods.Renorm.Coverage.Surface
