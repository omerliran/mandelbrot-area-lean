module

public import MandelbrotArea.PrimaryLiftMarked

/-!
# Departures from the central label along a primary lift
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m n i k : ℕ}

/-- Count the departures from zero in the first `t` steps starting at label `i`. -/
@[expose] public def turns (m i t : ℕ) : ℕ :=
  (t + if i = 0 then m else i-1) / (m+1)

public lemma turns_step (p : i ≤ m) (q : 0 < m) (n : ℕ) :
    turns m i (n+1) = turns m ((i+1)%(m+1)) n + if i = 0 then 1 else 0 := by
  by_cases h : i = 0
  · subst i
    have v : (0+1) % (m+1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [v]
    simpa only [turns, ite_true, ite_eq_right (by decide : (1 : ℕ) ≠ 0), Nat.sub_self,
      Nat.add_zero, show n+1+m = n+(m+1) by omega] using Nat.add_div_right n (Nat.succ_pos m)
  have v : (if (i+1)%(m+1) = 0 then m else (i+1)%(m+1)-1) = i := by
    rcases p.eq_or_lt with rfl | l
    · simp
    · rw [Nat.mod_eq_of_lt (by omega : i+1 < m+1), ite_eq_right (by omega)]
      omega
  simp only [turns, v, ite_eq_right h, Nat.add_zero, show n+1+(i-1) = n+i by omega]

public lemma turns_zero (p : i ≤ m) : turns m i 0 = 0 := by
  unfold turns
  apply Nat.div_eq_of_lt
  split <;> omega

public lemma turns_lower (p : k*(m+1) ≤ n) (i : ℕ) : k ≤ turns m i n :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (p.trans (Nat.le_add_right _ _))

public lemma turns_upper (p : i ≤ m) (n : ℕ) : turns m i n ≤ n := by
  unfold turns
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos m), Nat.succ_mul, Nat.mul_succ]
  split <;> omega

end MandelbrotArea.Periods.Renorm.Coverage.Windows
