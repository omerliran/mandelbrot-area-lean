module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Entire functions with polynomial growth

Cauchy's estimate on the circle of radius `1 + ‖z‖` bounds the derivative
of order equal to the growth exponent. Liouville then truncates the
Taylor expansion. A periodic polynomial agrees with its constant term
at all natural numbers, hence everywhere.
-/

open Set Metric

namespace MandelbrotArea.Periods.Stationary

variable {f : ℂ → ℂ}

private lemma top_constant (an : Differentiable ℂ f) {n : ℕ}
    (h : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖)^n) :
    ∃ m : ℂ, iteratedDeriv n f = fun _ ↦ m := by
  obtain ⟨C,growth⟩ := h
  have nn : 0 ≤ C := (norm_nonneg (f 0)).trans (by simpa using growth 0)
  have bound : Bornology.IsBounded (range (iteratedDeriv n f)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨n.factorial * (C * 2^n),?_⟩
    rintro _ ⟨z,rfl⟩
    have pos : 0 < 1 + ‖z‖ := by positivity
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (C := C * (2 * (1 + ‖z‖))^n) n pos an.diffContOnCl ?_).trans_eq ?_
    · intro w hw
      have l : ‖w‖ ≤ 1 + ‖z‖ + ‖z‖ := by
        rw [← mem_sphere_iff_norm.mp hw]
        simpa only [sub_add_cancel] using norm_add_le (w-z) z
      exact (growth w).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [l]) n) nn)
    · rw [mul_pow,← mul_assoc C,← mul_assoc,mul_div_cancel_right₀ _ (pow_pos pos n).ne']
  have ent (k : ℕ) : Differentiable ℂ (iteratedDeriv k f) := by
    induction k with
    | zero => rwa [iteratedDeriv_zero]
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact fun z ↦ (ih.analyticAt z).deriv.differentiableAt
  obtain ⟨m,eq⟩ := (ent n).exists_const_forall_eq_of_bounded bound
  exact ⟨m,funext eq⟩

/-- An entire function with polynomial growth has degree at most the
specified exponent. -/
public theorem poly_of_growth_le (an : Differentiable ℂ f) {n : ℕ}
    (h : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖)^n) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z, f z = P.eval z := by
  obtain ⟨m,top⟩ := top_constant an h
  have vanish (k : ℕ) (hk : n < k) : iteratedDeriv k f 0 = 0 := by
    rw [← Nat.sub_add_cancel hk.le,iteratedDeriv_eq_iterate,Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate,← iteratedDeriv_eq_iterate,top,iteratedDeriv_const,
      ite_eq_right (Nat.sub_pos_of_lt hk).ne']
  let a (k : ℕ) := (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  refine ⟨∑ k ∈ Finset.range (n+1), Polynomial.monomial k (a k),?_,?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  intro z
  rw [← Complex.taylorSeries_eq_of_entire' 0 z an,tsum_eq_sum (s := Finset.range (n+1)) ?_]
  · simp only [sub_zero,Polynomial.eval_finsetSum,Polynomial.eval_monomial,a]
  intro k hk
  have lt : n < k := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
  rw [vanish k lt,mul_zero,zero_mul]

/-- An entire function bounded by a power of one plus the norm is a polynomial. -/
public theorem poly_of_growth (an : Differentiable ℂ f) {n : ℕ}
    (h : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖)^n) :
    ∃ P : Polynomial ℂ, ∀ z, f z = P.eval z := by
  obtain ⟨P,_,eq⟩ := poly_of_growth_le an h
  exact ⟨P,eq⟩

/-- A polynomial bound of any fixed degree outside the middle strip
forces an entire function of period one to be constant. -/
public theorem periodic_growth_pow (an : Differentiable ℂ f) (per : Function.Periodic f 1)
    {n : ℕ} (growth : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖f z‖ ≤ C * (1 + ‖z‖)^n) :
    ∀ z, f z = f 0 := by
  obtain ⟨C,high⟩ := growth
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
    an.continuous.continuousOn
  let D := max (max 0 B) C
  have nn : 0 ≤ D := (le_max_left _ B).trans (le_max_left _ C)
  have global (z : ℂ) : ‖f z‖ ≤ D * (1+‖z‖)^n := by
    rcases le_total 1 |z.im| with hz|hz
    · exact (high z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    refine le_trans ?_ (le_mul_of_one_le_right nn
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))))
    rw [← per.sub_int_mul_eq ⌊z.re⌋,mul_one]
    refine (b _ ?_).trans ((le_max_right 0 B).trans (le_max_left _ C))
    rw [mem_closedBall,dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re,Complex.sub_im,Complex.intCast_re,Complex.intCast_im,sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le z.re))]
    linarith only [hz,Int.lt_floor_add_one z.re]
  obtain ⟨P,eq⟩ := poly_of_growth an ⟨D,global⟩
  have same : P = Polynomial.C (f 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨k,rfl⟩
    rw [mem_ofPred,← eq,Polynomial.eval_C]
    simpa only [mul_one] using per.nat_mul_eq k
  intro z
  rw [eq,same,Polynomial.eval_C]

/-- The cubic growth case at the ends of the period strip. -/
public theorem periodic_growth (an : Differentiable ℂ f) (per : Function.Periodic f 1)
    (growth : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖f z‖ ≤ C * (1 + ‖z‖)^3) :
    ∀ z, f z = f 0 :=
  periodic_growth_pow an per growth

end MandelbrotArea.Periods.Stationary
