module

public import MandelbrotArea.AllPeriods
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Eliminate the periodic points from the multiplier test

Given two parameters and a period q, form a double resultant. Its
roots in the last argument are exactly the products of a multiplier at
the first parameter with a multiplier at the second. Operations are over
an arbitrary domain to allow specialization to any parameter line.
-/

open Polynomial
open scoped ComplexConjugate

namespace MandelbrotArea.Periods

noncomputable section

variable {R : Type*} [CommRing R]

/-- Iterate in the polynomial ring with indeterminate initial point. -/
@[expose] public def iteratePoly (c : R) : ℕ → R[X]
  | 0 => X
  | n+1 => iteratePoly c n ^ 2 + C c

/-- Derivative in the initial point. -/
@[expose] public def multiplierPoly (c : R) : ℕ → R[X]
  | 0 => 1
  | n+1 => 2 * iteratePoly c n * multiplierPoly c n

@[expose] public def periodPoly (c : R) (q : ℕ) := iteratePoly c q - X

private lemma poly_degree [IsDomain R] (c : R) (q : ℕ) :
    (iteratePoly c q).Monic ∧ (iteratePoly c q).natDegree = 2^q := by
  induction q with
  | zero => simp [iteratePoly]
  | succ q ih =>
    have h : (C c).natDegree < (iteratePoly c q ^ 2).natDegree := by
      rw [natDegree_C, natDegree_pow, ih.2]
      positivity
    rw [iteratePoly, natDegree_add_eq_left_of_natDegree_lt h, natDegree_pow, ih.2, pow_succ' 2 q]
    exact ⟨(ih.1.pow 2).add_of_left (degree_lt_degree h), rfl⟩

public lemma monic_period [IsDomain R] (c : R) {q : ℕ} (hq : 0 < q) :
    (periodPoly c q).Monic := by
  refine (poly_degree c q).1.sub_of_left (degree_lt_degree ?_)
  rw [natDegree_X, (poly_degree c q).2]
  exact one_lt_pow₀ (by decide) hq.ne'

private lemma eval_orbit (φ : R →+* ℂ) (c : R) (z : ℂ) (q : ℕ) :
    eval₂RingHom φ z (iteratePoly c q) = (orbit (φ c) z q).1 ∧
    eval₂RingHom φ z (multiplierPoly c q) = (orbit (φ c) z q).2 := by
  induction q with
  | zero => simp [iteratePoly, multiplierPoly, orbit]
  | succ q ih =>
    rw [iteratePoly, multiplierPoly, map_add, map_pow, map_mul, map_mul, map_ofNat,
      ih.1, ih.2, orbit]
    simp [quad]

private lemma period_eval (φ : R →+* ℂ) (c : R) (z : ℂ) (q : ℕ) :
    eval₂RingHom φ z (periodPoly c q) = 0 ↔ (orbit (φ c) z q).1 = z := by
  rw [periodPoly, map_sub, (eval_orbit φ c z q).1, sub_eq_zero]
  simp

/-- Specialization need not preserve the degree of the second polynomial.
Monicity of the first one suffices. -/
private lemma common (φ : R →+* ℂ) (f g : R[X]) (hf : f.Monic) :
    φ (resultant f g) = 0 ↔
      ∃ z : ℂ, eval₂RingHom φ z f = 0 ∧ eval₂RingHom φ z g = 0 := by
  have h := resultant_eq_prod_eval (f.map φ) (g.map φ) g.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  rw [hf.natDegree_map, resultant_map_map, (hf.map φ).leadingCoeff, one_pow, one_mul] at h
  rw [h, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp only [mem_roots (hf.map φ).ne_zero, Polynomial.IsRoot.def, eval_map, coe_eval₂RingHom]

@[expose] public def innerRes (d m t : R) (q : ℕ) : R :=
  resultant (periodPoly d q) (C t - C m * multiplierPoly d q)

public lemma inner_iff [IsDomain R] (φ : R →+* ℂ) (d m t : R) {q : ℕ} (hq : 0 < q) :
    φ (innerRes d m t q) = 0 ↔
      ∃ y, (orbit (φ d) y q).1 = y ∧ φ t = φ m * (orbit (φ d) y q).2 := by
  rw [innerRes, common φ _ _ (monic_period _ hq)]
  simp only [period_eval, map_sub, map_mul, (eval_orbit φ d _ q).2, sub_eq_zero]
  simp

/-- A polynomial in the input parameters and target product t. -/
@[expose] public def doubleRes (c d t : R) (q : ℕ) : R :=
  resultant (periodPoly c q) (innerRes (C d) (multiplierPoly c q) (C t) q)

public theorem doubleRes_iff [IsDomain R] (φ : R →+* ℂ) (c d t : R) {q : ℕ} (hq : 0 < q) :
    φ (doubleRes c d t q) = 0 ↔
      ∃ x y, (orbit (φ c) x q).1 = x ∧ (orbit (φ d) y q).1 = y ∧
        φ t = (orbit (φ c) x q).2 * (orbit (φ d) y q).2 := by
  rw [doubleRes, common φ _ _ (monic_period _ hq)]
  simp only [period_eval, inner_iff _ _ _ _ hq, (eval_orbit φ c _ q).2]
  simp

end
end MandelbrotArea.Periods
