module

public import MandelbrotArea.BinaryCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recovering an exact coefficient from parity

Repeated squaring doubles the coefficient modulus at each step.
All polynomials remain nonnegative, which gives a simple bound for
the later remainder calculation.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

open Polynomial

namespace Binary

noncomputable section

/-- Polynomial of the b-th digit before specializing the first variable. -/
@[expose] public def row (n a b : ℕ) : ℕ[X] := (fuse (X : ℕ[X]) n a).coeff b

variable {n a b : ℕ}

private theorem row_bit (p : a < 2^n) (q : b < 2^n) (i : ℕ) :
    (row n a b).coeff i % 2 = if i = a &&& b then 1 else 0 := by
  have e := specialize (mapRingHom (Nat.castRingHom (ZMod 2))) (X : ℕ[X]) n a b
  change (row n a b).map _ = (fuse (Polynomial.map _ X) n a).coeff b at e
  rw [map_X,parity _ n a b p q] at e
  have m := congrArg (fun P ↦ (P.coeff i).val) e
  rw [coeff_map,coeff_X_pow] at m
  rw [← ZMod.val_natCast]
  apply m.trans
  split <;> rfl

private def halve (P : ℕ[X]) : ℕ[X] := P.sum fun i u ↦ monomial i (u/2)

private lemma halve_coeff (P : ℕ[X]) (i : ℕ) : (halve P).coeff i = P.coeff i / 2 := by
  rw [halve,coeff_sum,Polynomial.sum_def]
  simp only [coeff_monomial,sum_ite_eq',mem_support_iff]
  split
  · rfl
  · rename_i h
    simp [not_ne_iff.mp h]

private theorem first (p : a < 2^n) (q : b < 2^n) :
    ∃ H : ℕ[X], row n a b = X^(a &&& b) + C 2 * H := by
  refine ⟨halve (row n a b),?_⟩
  ext i
  rw [coeff_add,coeff_X_pow,coeff_C_mul,halve_coeff,← row_bit p q,Nat.mod_add_div]

public theorem lift (p : a < 2^n) (q : b < 2^n) (k : ℕ) :
    ∃ H : ℕ[X], row n a b ^ (2^k) = X^((a &&& b)*2^k) + C (2*2^k) * H := by
  induction k with
  | zero => simpa using first p q
  | succ k ih =>
    obtain ⟨h,e⟩ := ih
    refine ⟨X^((a &&& b)*2^k)*h + C (2^k)*h^2,?_⟩
    rw [pow_succ,mul_assoc 2 (2^k) 2 |>.symm,← mul_assoc (a &&& b),pow_mul,pow_mul,e]
    simp only [map_mul,map_pow,map_ofNat]
    ring

public theorem at_value (n a b x : ℕ) :
    (row n a b).eval x = (fuse x n a).coeff b := by
  have e := specialize (evalRingHom x) (X : ℕ[X]) n a b
  change (row n a b).eval x = (fuse (X.eval x) n a).coeff b at e
  rwa [eval_X] at e

end

end Binary

end MandelbrotArea.ArithmeticTerm
