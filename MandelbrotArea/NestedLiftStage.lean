module

public import MandelbrotArea.NestedLiftBasic

/-!
# Nested physical layouts for the initial and later stages
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m n k u : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {S T : Layout (Fin (m+1))}

/-- At admissible stages the later islands lie inside their disjoint
initial islands. The stage bounds enter only in constructing the layouts. -/
public theorem AtStage.nested (h : AtStage S x ψ φ s G k 0) (t : AtStage T x ψ φ s G k u)
    (d : Windows.Block r b m n x ψ φ s G k) (_p : 2 ≤ m) (_l : u ≤ 8*(m+1))
    (a : ∀ i, S.chart i 0 = (quad x)^[i.val] 0)
    (e : ∀ i, T.chart i 0 = (quad x)^[i.val] 0) : NestedEnds S T := by
  refine ⟨?_,?_,fun i => (a i).trans (e i).symm⟩
  · intro i j ne
    rw [h.2 i,h.2 j]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with q | q
    · exact d.legs.piece_disjoint d.frame.base q (Nat.le_of_lt_succ j.isLt) s _ _
    exact (d.legs.piece_disjoint d.frame.base q (Nat.le_of_lt_succ i.isLt) s _ _).symm
  · intro i
    rw [t.2 i,h.2 i,Windows.hole,Windows.hole,turns_zero (Nat.le_of_lt_succ i.isLt)]
    exact d.frame.piece_anti d.slice G i.val (Nat.le_add_right _ _)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
