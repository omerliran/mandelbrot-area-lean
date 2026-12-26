module

public import MandelbrotArea.VisitWordBasic

/-!
# Counting the lifted components seen along a physical word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {P G : ℂ → ℂ}
  {M : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {a z : ℂ} {s α β : ℝ} {ω : List C(I,ℂ)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}

public theorem seen_count (w : PhysicalWord f (Subset.refl _) cE α a β z ω)
    (nil : ∀ u v a, Connector f (Subset.refl _) cE u v a →
      ∃ Y, E.seen B P G s u v ⊆ {Y})
    (cons : ∀ u v a z, DiskGap M D (E.leaf s) u v a z → ∀ α β,
      E.seen B P G s α β ⊆ E.seen B P G s α u ∪ E.seen B P G s v β) :
    (E.seen B P G s α β).Finite ∧ (E.seen B P G s α β).ncard ≤ ω.length + 1 := by
  induction w with
  | nil u =>
    obtain ⟨Y, sub⟩ := nil _ _ _ u
    exact ⟨(finite_singleton Y).subset sub,
      (ncard_le_ncard sub (finite_singleton Y)).trans_eq (ncard_singleton Y)⟩
  | @cons α β α₁ β₁ a b y ω u g _ _ ih =>
    obtain ⟨Y, head⟩ := nil _ _ _ u
    have sub := (cons _ _ _ _ g α β).trans (union_subset_union head (Subset.refl _))
    have fin := (finite_singleton Y).union ih.1
    refine ⟨fin.subset sub, (ncard_le_ncard sub fin).trans ((ncard_union_le _ _).trans ?_)⟩
    rw [ncard_singleton, List.length_cons, add_comm 1]
    exact Nat.add_le_add_right ih.2 1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
