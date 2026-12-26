module

public import MandelbrotArea.DiskPostBasic
import Mathlib.Data.Nat.ModEq

/-!
# Positive orbit times in a fixed residue class over eight periods
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m i : ℕ}

public theorem rawPost_times (v : i ≤ m) :
    let R := {r : ℕ | (0 < r ∧ r ≤ 8*(m+1)) ∧ r%(m+1) = i}
    R.Nonempty ∧ R.Finite ∧ R.ncard ≤ 8 := by
  intro R
  let period (r : ℕ) := (r-1)/(m+1)
  have maps : MapsTo period R (↑(Finset.range 8) : Set ℕ) := by
    rintro r ⟨⟨pr, br⟩, _⟩
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr (by omega))
  have inj : InjOn period R := by
    rintro r ⟨⟨pr, _⟩, hr⟩ t ⟨⟨pt, _⟩, ht⟩ eq
    have cong : r ≡ t [MOD m+1] := hr.trans ht.symm
    have rem : (r-1)%(m+1) = (t-1)%(m+1) := cong.sub_right pr pt
    change (r-1)/(m+1) = (t-1)/(m+1) at eq
    have same : r-1 = t-1 := by
      rw [← Nat.mod_add_div (r-1) (m+1), rem, eq, Nat.mod_add_div]
    omega
  have fin := (Finset.range 8).finite_toSet
  refine ⟨?_, fin.of_injOn maps inj, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | pos
    · exact ⟨m+1, ⟨Nat.succ_pos _, by omega⟩, Nat.mod_self _⟩
    exact ⟨i, ⟨pos, by omega⟩, Nat.mod_eq_of_lt (Nat.lt_succ_of_le v)⟩
  simpa only [ncard_coe_finset, Finset.card_range] using
    ncard_le_ncard_of_injOn period (fun _ u => maps u) inj fin

end MandelbrotArea.Periods.Renorm.Coverage.Surface
