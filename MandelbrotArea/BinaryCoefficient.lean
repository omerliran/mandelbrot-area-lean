module

public import MandelbrotArea.PackedTrajectories
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Converting binary conjunction to arithmetic

The coefficient trick of Shunia and Prunescu, arXiv:2610.13365,
Appendix A.1. We prove the parity identity over an arbitrary
semiring of characteristic two by peeling off the last digit.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

open Polynomial

namespace Binary

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The low n bits of a and its complement allocate the factors. -/
@[expose] public noncomputable def fuse (z : R) (n a : ℕ) : R[X] :=
  (1 + C z * X)^a * (1 + X)^(2^n-1-a)

public lemma specialize (g : R →+* S) (z : R) (n a b : ℕ) :
    g ((fuse z n a).coeff b) = (fuse (g z) n a).coeff b := by
  rw [← coeff_map]
  simp [fuse]

private lemma read_even (f : R[X]) (v : R) (b : ℕ) :
    ((1 + C v * X) * Polynomial.expand R 2 f).coeff (2*b) = f.coeff b := by
  rw [add_mul,one_mul,mul_assoc,coeff_add,coeff_expand_mul' (by decide),coeff_C_mul]
  cases b with
  | zero => simp
  | succ b =>
    rw [show 2*b.succ = (2*b+1)+1 by omega,coeff_X_mul,
      coeff_expand (by decide),ite_eq_right (by omega),mul_zero,add_zero]

private lemma read_odd (f : R[X]) (v : R) (b : ℕ) :
    ((1 + C v * X) * Polynomial.expand R 2 f).coeff (2*b+1) = v*f.coeff b := by
  rw [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_expand_mul' (by decide),
    coeff_expand (by decide),ite_eq_right (by omega),zero_add]

variable [CharP R 2]

private lemma split (z : R) (n a : ℕ) (p : a < 2^n) (e : Bool) :
    fuse z (n+1) (Nat.bit e a) =
      (1 + C (if e then z else 1) * X) * Polynomial.expand R 2 (fuse (z^2) n a) := by
  unfold fuse
  have f (t : R[X]) : 1+t^2 = (1+t)^2 := by rw [CharTwo.add_sq,one_pow]
  simp only [map_mul,map_pow,map_add,map_one,expand_X,expand_C,← mul_pow,f]
  cases e <;> simp only [Nat.bit_false,Nat.bit_true,Bool.false_eq_true,↓reduceIte,map_one,one_mul]
  · rw [show 2^(n+1)-1-2*a = 2*(2^n-1-a)+1 by rw [pow_succ]; omega,pow_add,pow_mul,
      pow_mul,pow_one]
    ring
  · rw [show 2^(n+1)-1-(2*a+1) = 2*(2^n-1-a) by rw [pow_succ]; omega,pow_add,pow_mul,
      pow_mul,pow_one]
    ring

public theorem parity (z : R) (n a b : ℕ) (p : a < 2^n) (q : b < 2^n) :
    (fuse z n a).coeff b = z^(a &&& b) := by
  induction n generalizing z a b with
  | zero =>
    rw [pow_zero] at p q
    simp [show a = 0 by omega,show b = 0 by omega,fuse]
  | succ n ih =>
    induction a using Nat.bitCasesOn with
    | bit e a =>
      induction b using Nat.bitCasesOn with
      | bit t b =>
        have u : a < 2^n := by rw [pow_succ] at p; cases e <;> simp [Nat.bit] at p <;> omega
        have v : b < 2^n := by rw [pow_succ] at q; cases t <;> simp [Nat.bit] at q <;> omega
        rw [Nat.land_bit,split z n a u]
        cases t
        · simp only [Nat.bit_false,Bool.and_false,read_even,ih _ _ _ u v,← pow_mul]
        · rw [Nat.bit_true,read_odd,ih _ _ _ u v,← pow_mul]
          cases e <;> simp [pow_succ']

end Binary

end MandelbrotArea.ArithmeticTerm
