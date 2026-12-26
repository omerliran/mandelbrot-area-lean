module

public import MandelbrotArea.ExitChargeBasic

/-!
# Width bound for distinct directed lanes with a common source
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m : ℕ} {S : Layout (Fin (m+1))} {ι : Type}

public theorem Layout.one_source [Fintype ι] (f : ι → Lane S × Bool)
    (i : Fin (m+1)) (v : Injective f) (l : ∀ t, Lane.source (f t) = i) :
    (∑ t, ((f t).1.rep.span+2)) ≤ S.width i + 4*Fintype.card ι := by
  let e := Equiv.ofInjective f v
  let _ := Fintype.ofEquiv ι e
  have widths : (∑ t, ((f t).1.rep.span - 2)) ≤ S.width i := by
    calc
      _ = ∑ k : ↥(range f), volume.real ((Lane.station k.val).piece i) := by
        refine Fintype.sum_equiv e _ _ ?_
        intro t
        have label : i = (Lane.station (f t)).label := (l t).symm
        rw [← Lane.piece_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · rfl
        intro j _ hj
        simp [Entry.piece, ← label, hj]
      _ ≤ S.width i := (le_add_of_nonneg_left measureReal_nonneg).trans_eq
        (S.rest_sum i (range f))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at widths
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith only [widths]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
