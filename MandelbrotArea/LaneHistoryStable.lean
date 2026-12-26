module

public import MandelbrotArea.LaneHistoryBasic

/-!
# A step with no new unoriented lane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m : ℕ}

/-- Strict growth at all candidate steps would require at least four
lanes per label, exceeding the total lane count. -/
public theorem Layout.stable_level (B : Layout (Fin (m+1))) (A : ℕ → Set C(I,ℂ)) :
    ∃ t, 4*(m+1) ≤ t ∧ t < 8*(m+1) ∧ B.usedThrough A (t+1) = B.usedThrough A t := by
  have := Lane.finite B
  let _ := Fintype.ofFinite (Lane B)
  by_contra never
  have growth (k : ℕ) (h : k ≤ 4*(m+1)) : k ≤ (B.usedThrough A (4*(m+1)+k)).ncard := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have mono := B.usedThrough_mono A (Nat.le_succ (4*(m+1)+k))
      have strict : B.usedThrough A (4*(m+1)+k) ⊂ B.usedThrough A (4*(m+1)+k+1) :=
        ⟨mono, fun rev => never ⟨_, by omega, by omega, Subset.antisymm rev mono⟩⟩
      exact (ih (Nat.le_of_succ_le h)).trans_lt (ncard_lt_ncard strict)
  have lower := (growth _ le_rfl).trans (ncard_le_card _)
  rw [Nat.card_eq_fintype_card] at lower
  have cast := Nat.cast_le (α := ℝ) |>.mpr lower
  have upper := Lane.card B
  rw [Fintype.card_fin] at upper
  rw [Nat.cast_mul, Nat.cast_ofNat] at cast
  linarith only [cast, upper, Nat.cast_pos (α := ℝ) |>.mpr (Nat.succ_pos m)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
