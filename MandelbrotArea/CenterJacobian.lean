module

public import MandelbrotArea.CopyTowers
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transversality at every superattracting center

The critical relations have no multiple roots. The proof uses the
integrality of the orbit and the congruence of its derivative to one
modulo two. It does not require a multiplier uniformization theorem.
-/

open Polynomial Set Filter
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def gleason : ℕ → ℤ[X]
  | 0 => X
  | n+1 => gleason n ^ 2 + X

public lemma gleason_eval (n : ℕ) (c : ℂ) : aeval c (gleason n) = critical n c := by
  induction n with
  | zero => simp [gleason,critical]
  | succ n ih => simp [gleason,critical,ih]

public lemma gleason_monic (n : ℕ) : (gleason n).Monic ∧ (gleason n).natDegree = 2^n := by
  induction n with
  | zero => simp [gleason]
  | succ n ih =>
    have l : (X : ℤ[X]).natDegree < (gleason n ^ 2).natDegree := by
      rw [natDegree_X,natDegree_pow,ih.2]
      have : 0 < 2^n := Nat.pow_pos (by decide)
      omega
    rw [gleason,natDegree_add_eq_left_of_natDegree_lt l,natDegree_pow,ih.2,pow_succ' 2 n]
    exact ⟨(ih.1.pow 2).add_of_left (degree_lt_degree l),rfl⟩

public theorem center_integral {a : ℂ} {n : ℕ} (h : critical n a = 0) : IsIntegral ℤ a :=
  ⟨gleason n,(gleason_monic n).1,(gleason_eval n a).trans h⟩

public lemma integral_values {a : ℂ} (h : IsIntegral ℤ a) (n : ℕ) :
    IsIntegral ℤ (critical n a) ∧ IsIntegral ℤ (deriv (critical n) a) := by
  induction n with
  | zero => simpa [critical] using And.intro h (isIntegral_one (R := ℤ) (B := ℂ))
  | succ n ih =>
    have two : IsIntegral ℤ (2:ℂ) := by
      rw [← one_add_one_eq_two]
      exact isIntegral_one.add isIntegral_one
    rw [param_succ,critical]
    exact ⟨(ih.1.pow 2).add h,((two.mul ih.1).mul ih.2).add isIntegral_one⟩

private lemma half_impossible : ¬ IsIntegral ℤ ((-1/2:ℚ) : ℂ) := by
  intro hint
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp hint)
  have e : (2:ℚ)*z = -1 := by
    rw [show (z:ℚ) = -1/2 by simpa using hz]
    norm_num
  have : 2*z = -1 := by exact_mod_cast e
  omega

public theorem center_simple {a : ℂ} {n : ℕ} (h : critical n a = 0) :
    deriv (critical n) a ≠ 0 := by
  cases n with
  | zero => simp [critical]
  | succ n =>
    intro e
    rw [param_succ] at e
    obtain ⟨u,v⟩ := integral_values (center_integral h) n
    have t : ((-1/2:ℚ) : ℂ) = critical n a * deriv (critical n) a := by
      push_cast
      linear_combination -e/2
    exact half_impossible (t.symm ▸ u.mul v)

@[expose] public def centerDerivative (a : ℂ) (n : ℕ) :=
  2 * dyn a n * deriv (critical n) a

public lemma dyn_before_return {a : ℂ} {n : ℕ} (first : ∀ i < n, critical i a ≠ 0) :
    dyn a n ≠ 0 := by
  induction n with
  | zero => simp [dyn,orbit]
  | succ n ih =>
    rw [dyn_succ]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (first n (by omega)))
      (ih (fun i hi ↦ first i (by omega)))

public theorem centerDerivative_ne {a : ℂ} {n : ℕ} (h : critical n a = 0)
    (first : ∀ i < n, critical i a ≠ 0) : centerDerivative a n ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (dyn_before_return first)) (center_simple h)

end
end MandelbrotArea.Periods
