module

public import MandelbrotArea.BinaryLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact modular extraction

Weighting the coefficients by c^i absorbs the factor from replacing
each x^m by c. This avoids degree estimates, at the cost of using
a slightly larger base.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

open Polynomial

namespace Binary

variable {n a b m x d c : ℕ}

private lemma reduce (P : ℕ[X]) (h : 0 < m) (g : 0 < c) (l : c ≤ x) :
    ∃ k, P.eval x ≡ k [MOD x^m-c] ∧ k ≤ P.eval c * x^(m-1) := by
  let r (i : ℕ) := x^(i%m)*c^(i/m)
  refine ⟨∑ i ∈ range (P.natDegree+1), P.coeff i*r i,?_,?_⟩
  · rw [eval_eq_sum_range]
    apply word.fold_sum
    intro i _
    have e := ((Nat.modEq_sub (l.trans (Nat.le_self_pow h.ne' x))).pow (i/m)).mul_left (x^(i%m))
    rw [← pow_mul,← pow_add,Nat.mod_add_div] at e
    exact e.mul_left _
  · rw [eval_eq_sum_range,sum_mul]
    refine sum_le_sum (fun i _ ↦ ?_)
    rw [mul_assoc,mul_comm (c^i)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (by have := Nat.mod_lt i h; omega))
      (Nat.pow_le_pow_right g (Nat.div_le_self _ _)))

private lemma strict (A : ℕ) (h : 0 < m) (l : A+(c+1) ≤ x) : A * x^(m-1) < x^m-c := by
  have v := Nat.mul_le_mul_right (x^(m-1)) l
  rw [add_mul,← pow_succ',Nat.sub_add_cancel h] at v
  have := Nat.mul_le_mul_left (c+1) (Nat.one_le_pow (m-1) x (by omega))
  omega

public theorem remainder {P : ℕ[X]} (h : 0 < m) (g : 0 < c) (l : P.eval c + (c+1) ≤ x)
    (w : ∃ H : ℕ[X], P = X^(d*m) + C (2*m) * H) :
    P.eval x % (x^m-c) % (2*m) = c^d % (2*m) := by
  have two : c ≤ x := by omega
  have pos : 0 < x := by omega
  obtain ⟨H,rfl⟩ := w
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X] at l ⊢
  obtain ⟨k,e,bk⟩ := reduce H h g two
  have v := (Nat.modEq_sub (show c ≤ x^m by
    exact two.trans (Nat.le_self_pow h.ne' x))).pow d
  rw [← pow_mul,mul_comm m d] at v
  have t : c^d + 2*m*k < x^m-c := by
    apply lt_of_le_of_lt _ (strict _ h l)
    rw [add_mul,mul_assoc (2*m)]
    exact Nat.add_le_add ((Nat.pow_le_pow_right g
      (Nat.le_mul_of_pos_right d h)).trans (Nat.le_mul_of_pos_right _ (pow_pos pos _)))
      (Nat.mul_le_mul_left _ bk)
  rw [word.low (v.add (e.mul_left _)) t,Nat.add_mul_mod_self_left]

private lemma bounded (P : ℕ[X]) (b : ℕ) : P.coeff b ≤ P.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow,mul_one]
  by_cases v : P.natDegree < b
  · rw [coeff_eq_zero_of_natDegree_lt v]
    exact Nat.zero_le _
  exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))

public lemma read (P : ℕ[X]) {y : ℕ} (p : P.eval 1 < y) (b : ℕ) :
    digit y (P.eval y) b = P.coeff b := by
  rw [eval_eq_sum_range' (n := P.natDegree + b + 1) (by omega)]
  exact word.read (f := P.coeff) (by omega) (fun i _ ↦ (bounded P i).trans_lt p) b (by omega)

public lemma estimate (n a b x : ℕ) :
    (row n a b).eval x < (1+x)^a * 2^(2^n-1-a) + 1 := by
  rw [at_value]
  apply Nat.lt_succ_of_le
  apply (bounded _ _).trans
  rw [fuse,eval_mul,eval_pow,eval_pow,eval_add,eval_add,eval_mul,eval_C,eval_one,eval_X,mul_one]

end Binary

end MandelbrotArea.ArithmeticTerm
