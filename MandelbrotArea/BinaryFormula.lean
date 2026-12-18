module

public import MandelbrotArea.BinaryRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A formula without valuation or logarithm

Use x^m congruent to 1+B, with B² = 2m, in place of the usual 2.
After taking the second remainder the answer d appears as 1+B*d.
Even the last step uses only ordinary natural division.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

open Polynomial

namespace Binary

variable {B d : ℕ}

private lemma linear (B d : ℕ) : (1+B)^d ≡ 1+B*d [MOD B^2] := by
  induction d with
  | zero => simp [Nat.ModEq]
  | succ d ih =>
    rw [pow_succ]
    apply (ih.mul_right (1+B)).trans
    rw [show (1+B*d)*(1+B) = (1+B*(d+1))+B^2*d by ring]
    exact Nat.add_mul_mod_self_left _ _ _

public lemma decode (p : 1 < B) (h : d < B) :
    (1+B)^d % B^2 / B = d := by
  have r : 1+B*d < B^2 := by
    have e := Nat.mul_le_mul_left B (show d+1 ≤ B from h)
    rw [mul_add,mul_one,← sq] at e
    omega
  rw [word.low (linear _ _) r,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt p,zero_add]

/-- All variables in this expression range over natural numbers. -/
@[expose] public def mask (a b : ℕ) : ℕ :=
  let u := 2^(a+b+1)-1-a
  let B := 2^(a+1)
  let m := 2^(a+a+1)
  let c := 1+B
  let x := ((1+c)^a*2^u)^m+(c+1)
  let y := (1+x)^a*2^u+1
  let j := (1+x*y)^a*(1+y)^u / y^b % y
  j^m % (x^m-c) % (2*m) / B

public theorem mask_eq (a b : ℕ) : mask a b = a &&& b := by
  let n := a+b+1
  let u := 2^n-1-a
  let B := 2^(a+1)
  let m := 2^(a+a+1)
  let c := 1+B
  let x := ((1+c)^a*2^u)^m+(c+1)
  let y := (1+x)^a*2^u+1
  have p : a < 2^n := lt_trans (by unfold n; omega) Nat.lt_two_pow_self
  have q : b < 2^n := lt_trans (by unfold n; omega) Nat.lt_two_pow_self
  have e : digit y ((fuse x n a).eval y) b = (row n a b).eval x := by
    rw [at_value]
    apply read
    simp only [fuse,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_C,mul_one]
    exact Nat.lt_succ_self _
  simp only [fuse,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_C] at e
  have bound : (row n a b ^ m).eval c + (c+1) ≤ x := by
    rw [eval_pow]
    exact Nat.add_le_add (Nat.pow_le_pow_left
      (Nat.le_of_lt_succ (estimate n a b c)) m) le_rfl
  change digit y ((1+x*y)^a*(1+y)^u) b ^ m % (x^m-c) % (2*m) / B = _
  have r : 2*m = B^2 := by
    unfold m B
    rw [← pow_succ',← pow_mul,show a+a+1+1 = (a+1)*2 by omega]
  rw [e,← eval_pow,remainder (m := m) (by positivity) (by positivity) bound
    (lift p q (a+a+1)),r]
  apply decode
  · unfold B
    exact Nat.one_lt_two_pow (by omega)
  · exact lt_of_le_of_lt Nat.and_le_left
      (lt_trans (show a < a+1 by omega) Nat.lt_two_pow_self)

end Binary

end MandelbrotArea.ArithmeticTerm
