module

public import MandelbrotArea.StartIslandBasic

/-!
# Open verticals avoid the starting island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {T Y : Set ℂ} {x z : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}

public theorem StartIsland.avoids (h : StartIsland E B x n P G F i Y)
    (d : Recovered x n P (E.physical J) G F) (m : J ⊆ E.baseInterval)
    (j : s ∈ J) (p : t ∈ Ioo (0:ℝ) 1) : E.rise G s t ∉ Y := by
  intro y
  have a : F (G (E.leaf s t)) ∈ A.island i := h.back y
  rw [d.left (Passage.leaf_physical (m j) j (Ioo_subset_Icc_self p))] at a
  exact disjoint_left.mp (A.misses i) a (Passage.leaf_inside (m j) p)

public theorem StartIsland.short (h : StartIsland E B x n P G F i Y)
    (d : Recovered x n P (E.physical J) G F) (m : J ⊆ E.baseInterval)
    (f : Flanks E G J T α β u v) (k : z ∈ E.shortRails G α β u v) (y : z ∈ Y) :
    P z ∉ interior (B.island i) := by
  have rim (r t : ℝ) (j : r ∈ J) (p : t ∈ Ico (0:ℝ) 1) (e : E.rise G r t = z) :
      P z ∉ interior (B.island i) := by
    rcases p.1.eq_or_lt with a | a
    · rw [← e, ← a]
      exact h.rim r (m j)
    exact (h.avoids d m j ⟨a, p.2⟩ (e.symm ▸ y)).elim
  rcases k with ⟨t, p, e⟩ | ⟨t, p, e⟩
  · exact rim α t f.left ⟨p.1, p.2.trans_le f.first.2⟩ e
  · exact rim β t f.right ⟨p.1, p.2.trans_le f.last.2⟩ e

end MandelbrotArea.Periods.Renorm.Coverage.Surface
