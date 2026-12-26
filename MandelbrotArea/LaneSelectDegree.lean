module

public import MandelbrotArea.LaneSelectBasic

/-!
# Bounding the number of selected lanes at each end
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {θ : ℝ} {q : ℕ}

public theorem Layout.selected_degree [Fintype Idx] (S : Layout Idx) (i : Idx)
    (a : 0 < θ) (b : S.width i ≤ q * θ) :
    (S.outgoing i θ).ncard ≤ q ∧ (S.incoming i θ).ncard ≤ q := by
  let := Lane.finite S
  let := Fintype.ofFinite ↥(S.outgoing i θ)
  have piece (k : ↥(S.outgoing i θ)) : θ ≤ volume.real ((Lane.station k.val).piece i) := by
    have label : i = (Lane.station k.val).label := k.property.2.symm
    refine (show θ ≤ k.val.1.rep.span - 2 from k.property.1).trans_eq ?_
    rw [← Lane.piece_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    intro j _ hj
    simp [Entry.piece,← label,hj]
  have bound : (S.outgoing i θ).ncard ≤ q := by
    have w : (∑ _ : ↥(S.outgoing i θ), θ) ≤ S.width i := by
      exact (Finset.sum_le_sum (fun k _ => piece k)).trans
        ((le_add_of_nonneg_left measureReal_nonneg).trans_eq (S.rest_sum i (S.outgoing i θ)))
    rw [Finset.sum_const,Finset.card_univ,Set.fintypeCard_eq_ncard,nsmul_eq_mul] at w
    exact_mod_cast (mul_le_mul_iff_left₀ a).mp (w.trans b)
  refine ⟨bound,le_trans ?_ bound⟩
  exact ncard_le_ncard_of_injOn Lane.opposite (fun _ h => ⟨h.1,h.2⟩)
    (Lane.opposite_inj S).injOn (Set.toFinite _)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
