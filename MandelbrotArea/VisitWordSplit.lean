module

public import MandelbrotArea.VisitWordBasic

/-!
# Splitting the set of lifted visits across a physical gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {M : Set ℂ} {D : ℂ → Set ℂ}
  {x z a : ℂ} {n : ℕ} {s u v : ℝ}

public theorem DiskGap.split_seen (g : DiskGap M D (E.leaf s) u v a z)
    (p₀ : DiskMatch B x n M D) (d : Recovered x n P (E.physical J) G F)
    (l : s ∈ E.baseInterval) (j : s ∈ J) (α β : ℝ) :
    E.seen B P G s α β ⊆ E.seen B P G s α u ∪ E.seen B P G s v β := by
  rintro Y ⟨h, t, ht, hit⟩
  rcases le_or_gt t u with left | low
  · exact Or.inl ⟨h, t, ⟨ht.1, left⟩, hit⟩
  rcases le_or_gt v t with right | high
  · exact Or.inr ⟨h, t, ⟨right, ht.2⟩, hit⟩
  have time : t ∈ Icc (0 : ℝ) 1 :=
    ⟨g.left.time.1.trans low.le, high.le.trans g.right.time.2⟩
  obtain ⟨w, hw⟩ := (p₀.hit_iff d l j time).mp (Layout.lifted_exterior h hit)
  exact (g.clear t ⟨low, high⟩ w hw.mark hw.point).elim

end MandelbrotArea.Periods.Renorm.Coverage.Surface
