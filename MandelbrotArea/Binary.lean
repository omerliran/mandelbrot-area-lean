module

public import MandelbrotArea.Coefficients
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
## Exact denominators at powers of two

Rescale the coefficient of degree m+1 in the j-th cascade by 2·4^(m-j).
The recurrence becomes integral. Modulo 2 its first level reduces to
a self-convolution, whose paired terms cancel except for the midpoint.
-/

open Finset

namespace MandelbrotArea.Binary

private lemma shift_large (j : ℕ) : j + 1 ≤ shift j := by
  have := Nat.lt_two_pow_self (n := j + 1)
  unfold shift
  omega

/-- The scaled cascade. This version is for divisibility arguments.
The table in Coefficients.lean avoids recomputing the subproblems. -/
private def z (j m : ℕ) : ℤ :=
  if m + 1 < 2^j then 0 else
    2 * z (j + 1) m -
    4^j * (∑ i : Fin m, z j i * z j (m - 1 - i)) -
    if shift j ≤ m then 2 * 4^(shift j - 1 - j) * z 0 (m - shift j)
    else if shift j = m + 1 then 4^(m-j) else 0
termination_by (m, m + 1 - j)
decreasing_by
  all_goals
    have := Nat.lt_two_pow_self (n := j)
    have := shift_pos j
    first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

private lemma scaled (j m : ℕ) :
    2 * (4 : ℂ)^m * a j (m+1) = 4^j * (z j m : ℂ) := by
  rw [z]
  split
  · rename_i h
    rw [a_vanish h, Int.cast_zero, mul_zero, mul_zero]
  · rename_i h
    have hu := scaled (j + 1) m
    rw [pow_succ] at hu
    have cross : (4 : ℂ)^m * (∑ i ∈ range m, a j (i+1) * a j (m-i)) =
        4^j * (4^j * ((∑ i : Fin m, z j i * z j (m-1-i) : ℤ) : ℂ)) := by
      rw [← Fin.sum_univ_eq_sum_range, Int.cast_sum, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have hi := i.isLt
      have el := scaled j i
      have er := scaled j (m-1-i)
      rw [show m - 1 - i + 1 = m - i by omega] at er
      rw [Int.cast_mul]
      calc
        _ = (2 * 4^(i : ℕ) * a j (i+1)) * (2 * 4^(m-1-i) * a j (m-i)) := by
          conv_lhs => rw [show (4 : ℂ)^m = 4^((i : ℕ) + (m-1-i) + 1) by
            congr 1; omega, pow_succ, pow_add]
          ring
        _ = _ := by rw [el, er]; ring
    have hs := shift_large j
    have extra : (4 : ℂ)^m * (if shift j ≤ m+1 then a 0 (m+1-shift j) else 0) =
        4^j * ((if shift j ≤ m then 2 * 4^(shift j - 1 - j) * z 0 (m - shift j)
          else if shift j = m+1 then 4^(m-j) else 0 : ℤ) : ℂ) := by
      by_cases d : shift j ≤ m
      · rw [ite_eq_left (show shift j ≤ m+1 by omega), ite_eq_left d,
          show m+1-shift j = m-shift j+1 by omega]
        have e := scaled 0 (m-shift j)
        rw [pow_zero, one_mul] at e
        push_cast
        rw [← e]
        conv_lhs => rw [show (4 : ℂ)^m = 4^(j + (shift j-1-j) + (m-shift j) + 1) by
          congr 1; omega, pow_succ, pow_add, pow_add]
        ring
      · rw [ite_eq_right d]
        by_cases eq : shift j = m+1
        · rw [eq, ite_eq_left le_rfl, Nat.sub_self, a_constant, ite_eq_left rfl]
          push_cast
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' (show j ≤ m by omega)]
        · rw [ite_eq_right (show ¬shift j ≤ m+1 by omega), ite_eq_right eq]
          simp
    rw [a_recurrence j m, Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow]
    norm_num only [Int.cast_ofNat]
    linear_combination hu / 2 - cross - extra
termination_by (m, m + 1 - j)
decreasing_by
  all_goals
    have := Nat.lt_two_pow_self (n := j)
    have := shift_pos j
    first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

private lemma midpoint (r : ℕ) (f : ℕ → ℤ) :
    (∑ i : Fin (2*r+1), f i * f (2*r+1-1-i)) =
      2 * (∑ i ∈ range r, f i * f (2*r-i)) + f r ^ 2 := by
  let g := fun i ↦ f i * f (2*r-i)
  have pair : (∑ i ∈ range r, g (r+1+i)) = ∑ i ∈ range r, g i := by
    rw [← sum_range_reflect g]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    dsimp [g]
    rw [show 2*r-(r+1+i) = r-1-i by omega,
      show 2*r-(r-1-i) = r+1+i by omega, mul_comm]
  simp only [Nat.add_sub_cancel]
  rw [Fin.sum_univ_eq_sum_range g]
  conv_lhs => arg 1; rw [show 2*r+1 = r+1+r by omega]
  rw [sum_range_add, pair, sum_range_succ]
  have h : g r = f r ^ 2 := by simp [g, show 2*r-r = r by omega, pow_two]
  rw [h]
  change _ = 2 * (∑ i ∈ range r, g i) + _
  ring

private lemma odd_z (k : ℕ) : Odd (z 0 (2^k-1)) := by
  induction k with
  | zero =>
    have e : z 0 0 = -1 := by
      rw [z, z]
      norm_num [shift]
    simp [e]
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    rw [show 2^(k+1)-1 = 2*(2^k-1)+1 by rw [pow_succ]; omega]
    generalize 2^k-1 = r at ih ⊢
    rw [z, ite_eq_right (by simp), midpoint r (z 0), pow_zero, one_mul,
      ite_eq_left (show shift 0 ≤ 2*r+1 by unfold shift; omega)]
    exact ((even_two_mul _).sub_odd ((even_two_mul _).add_odd ih.pow)).sub_even
      ((even_two_mul _).mul_right _)

private lemma b_scaled (m : ℕ) : 2 * (4 : ℚ)^m * b m = z 0 m := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [b_correct, ← a_exterior, scaled, pow_zero, one_mul]

/-- Numerator of the partial sum when scaled by 4·16^m. -/
private def numerator : ℕ → ℤ
  | 0 => 4
  | m + 1 => 16 * numerator m - (m + 1 : ℕ) * z 0 (m + 1) ^ 2

private lemma factor_scaled (m : ℕ) :
    4 * (16 : ℚ)^m * factor (m+1) = numerator m := by
  induction m with
  | zero => simp [factor_eq, numerator]
  | succ m ih =>
    have eq : factor (m+1+1) = factor (m+1) - (m+1 : ℕ) * b (m+1)^2 := by
      rw [factor_eq, factor_eq, sum_range_succ, sub_add_eq_sub_sub]
    rw [eq, numerator, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_natCast, ← ih, ← b_scaled]
    have e : ((4 : ℚ)^(m+1))^2 = 16^(m+1) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [mul_pow, mul_pow, e, pow_succ (16 : ℚ)]
    ring

private lemma odd_numerator {k : ℕ} (hk : 0 < k) : Odd (numerator (2^k-1)) := by
  have h : Odd ((↑(2^k-1 : ℕ)) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    exact (even_two.pow_of_ne_zero hk.ne').sub_odd odd_one
  have hz := odd_z k
  cases e : 2^k-1 with
  | zero => simp [e] at h
  | succ m =>
    rw [e] at h hz
    rw [numerator]
    exact ((show Even (16 : ℤ) by decide).mul_right _).sub_odd (h.mul hz.pow)

/-- Exponent for a partial sum with indices strictly less than 2^k. -/
@[expose] public def exponent (k : ℕ) := 4 * 2^k - 2

private lemma scaled_pow (k : ℕ) :
    (2 : ℚ)^exponent k * factor (2^k) = numerator (2^k-1) := by
  have h := factor_scaled (2^k-1)
  have hpos := Nat.two_pow_pos k
  rw [Nat.sub_add_cancel hpos] at h
  have e : (2 : ℚ)^exponent k = 4 * 16^(2^k-1) := by
    rw [show exponent k = 2 + 4 * (2^k-1) by unfold exponent; omega, pow_add, pow_mul]
    norm_num
  rw [e]
  exact h

/-- The denominator is in lowest terms, including after all cancellation. -/
public theorem denominator {k : ℕ} (hk : 0 < k) :
    (factor (2^k)).den = 2^exponent k := by
  let d : ℤ := 2^exponent k
  have e : factor (2^k) = (numerator (2^k-1) : ℚ) / (d : ℚ) := by
    apply (eq_div_iff (by unfold d; positivity)).mpr
    rw [mul_comm]
    unfold d
    push_cast
    exact scaled_pow k
  have co : (numerator (2^k-1)).natAbs.Coprime d.natAbs := by
    unfold d
    rw [Int.natAbs_pow]
    exact (Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr (odd_numerator hk))).pow_right _
  rw [e]
  have hd := Rat.den_div_eq_of_coprime (by unfold d; positivity : 0 < d) co
  unfold d at *
  exact_mod_cast hd

end MandelbrotArea.Binary
