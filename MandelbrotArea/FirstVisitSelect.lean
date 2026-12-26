module

public import MandelbrotArea.FirstVisitBasic

/-!
# Selecting a prescribed number of earliest visits
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {h : ℕ}

public theorem first_subset {ι : Type} {V : Set ι} {f : ι → ℝ} (k : V.Finite)
    (p : h ≤ V.ncard) :
    ∃ W ⊆ V, W.ncard = h ∧ ∀ i ∈ W, ∀ j ∈ V, f j < f i → j ∈ W := by
  induction h with
  | zero => exact ⟨∅, empty_subset _, ncard_empty _, fun _ i ↦ i.elim⟩
  | succ h ih =>
    obtain ⟨W, sub, size, early⟩ := ih (Nat.le_of_succ_le p)
    have fin := k.subset sub
    have less : W.ncard < V.ncard := size.trans_lt (Nat.lt_of_succ_le p)
    obtain ⟨x, hx, least⟩ := Set.exists_min_image (V \ W) f (k.subset sdiff_subset)
      (sdiff_nonempty_of_ncard_lt_ncard less fin)
    refine ⟨insert x W, insert_subset hx.1 sub, ?_, ?_⟩
    · rw [ncard_insert_of_notMem hx.2 fin, size]
    intro i hi j hj lt
    apply mem_insert_of_mem
    rcases mem_insert_iff.mp hi with rfl | hW
    · by_contra out
      exact lt.not_ge (least j ⟨hj, out⟩)
    · exact early i hW j hj lt

end MandelbrotArea.Periods.Renorm.Coverage.Surface
