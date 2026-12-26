module

public import MandelbrotArea.TraceScanBasic

/-!
# Restricting traversals and their departing marks to a prefix
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {Q : ℂ → ℂ} {L : ℝ → ℂ}
  {w w' : List C(I,ℂ)}

public theorem Traversals.take (u : Traversals S Q L w) (n : ℕ) :
    Traversals S Q L (w.take n) := by
  obtain ⟨D, disj, sig⟩ := u
  have h : (w.take n).length ≤ w.length := by
    rw [List.length_take]
    exact min_le_right _ _
  refine ⟨fun i => D (i.castLE h), ?_, ?_⟩
  · intro i k ne
    exact disj (fun e => ne (Fin.ext (congrArg (@Fin.val w.length) e)))
  · intro i
    rw [List.get_eq_getElem, List.getElem_take]
    exact sig (i.castLE h)

public theorem sourcesOf_mono (u : List.IsPrefix w w') : sourcesOf w ⊆ sourcesOf w' := by
  obtain ⟨v, rfl⟩ := u
  unfold sourcesOf
  rw [List.map_append, List.toFinset_append]
  exact Finset.subset_union_left

public theorem sourcesOf_count (w : List C(I,ℂ)) : (sourcesOf w).card ≤ w.length := by
  unfold sourcesOf
  exact (List.toFinset_card_le _).trans_eq (List.length_map _)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
