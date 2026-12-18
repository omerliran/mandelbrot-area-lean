module

public import MandelbrotArea.Damped
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! Turn any linear differential equation with polynomial coefficients
into a relation between the scaled derivatives modulo O(exp(-s)). -/

open Asymptotics Real Filter Finset Polynomial
open scoped Topology

namespace MandelbrotArea.Damped
noncomputable section

private lemma poly_lim (p : ℝ[X]) :
    Tendsto (fun s ↦ p.eval (point s)) atTop (𝓝 (p.eval 1)) :=
  p.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp point_tendsto).1

private lemma poly_err (p : ℝ[X]) :
    (fun s ↦ p.eval 1 - p.eval (point s)) =O[atTop] fun s ↦ exp (-s) := by
  have d : X - C (1 : ℝ) ∣ p - C (p.eval 1) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  obtain ⟨r, hr⟩ := d
  have b := (isBigO_refl (fun s ↦ exp (-s)) atTop).mul ((poly_lim r).isBigO_one ℝ)
  simp only [mul_one] at b
  refine b.congr_left fun s ↦ ?_
  have e := congrArg (eval (point s)) hr
  simp only [eval_sub, eval_C, eval_mul, eval_X, point] at e ⊢
  linear_combination e

/-- If a relation holds, taking the constant terms at the endpoint
leaves an exponentially small residual. -/
private lemma constant_terms (v : ℕ → ℝ → ℝ) (m : ℕ)
    (hl : ∀ i, Tendsto (v i) atTop (𝓝 0))
    (hind : ∀ c : ℕ → ℝ,
      (fun s ↦ ∑ i ∈ range m, c i * v i s) =O[atTop] (fun s ↦ exp (-s)) →
      ∀ i < m, c i = 0)
    (p : ℕ → ℝ[X]) (q : ℝ[X])
    (e : ∀ᶠ s in atTop, ∑ i ∈ range m, (p i).eval (point s) * v i s = q.eval (point s)) :
    q.eval 1 = 0 ∧ ∀ i < m, (p i).eval 1 = 0 := by
  have hq : q.eval 1 = 0 := by
    have h := tendsto_finsetSum (range m) fun i _ ↦ (poly_lim (p i)).mul (hl i)
    simp only [mul_zero, sum_const_zero] at h
    exact tendsto_nhds_unique_of_eventuallyEq (poly_lim q) h (EventuallyEq.symm e)
  refine ⟨hq, hind (fun i ↦ (p i).eval 1) ?_⟩
  have he : (fun s ↦ ∑ i ∈ range m,
      ((p i).eval 1 - (p i).eval (point s)) * v i s) =O[atTop] fun s ↦ exp (-s) := by
    refine IsBigO.fun_sum (A := fun i s ↦ ((p i).eval 1 - (p i).eval (point s)) * v i s)
      fun i _ ↦ ?_
    simpa only [mul_one] using (poly_err (p i)).mul ((hl i).isBigO_one ℝ)
  refine (he.sub (poly_err q)).congr' ?_ EventuallyEq.rfl
  filter_upwards [e] with s hs
  simp only [sub_mul, sum_sub_distrib, hs, hq, zero_sub, sub_neg_eq_add, sub_add_cancel]

/-- Repeated division by X-1 removes every common zero at the endpoint. -/
public theorem polynomial_independent (v : ℕ → ℝ → ℝ) (m : ℕ)
    (hl : ∀ i, Tendsto (v i) atTop (𝓝 0))
    (hind : ∀ c : ℕ → ℝ,
      (fun s ↦ ∑ i ∈ range m, c i * v i s) =O[atTop] (fun s ↦ exp (-s)) →
      ∀ i < m, c i = 0)
    (p : ℕ → ℝ[X]) (q : ℝ[X])
    (e : ∀ᶠ s in atTop, ∑ i ∈ range m, (p i).eval (point s) * v i s = q.eval (point s)) :
    ∀ i < m, p i = 0 := by
  intro i hi
  generalize hn : (p i).natDegree = n
  induction n using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    obtain ⟨hq, hp⟩ := constant_terms v m hl hind p q e
    obtain ⟨r, hr⟩ := (dvd_iff_isRoot.mpr (IsRoot.def.mpr hq))
    have div (j : ℕ) : ∃ b : ℝ[X], j < m → p j = (X - C 1) * b := by
      by_cases hj : j < m
      · obtain ⟨b, hb⟩ := (dvd_iff_isRoot.mpr (IsRoot.def.mpr (hp j hj)))
        exact ⟨b, fun _ ↦ hb⟩
      · exact ⟨0, fun h ↦ (hj h).elim⟩
    choose b hb using div
    by_contra hpi
    have hbi : b i ≠ 0 := fun h ↦ hpi (by rw [hb i hi, h, mul_zero])
    have lt : (b i).natDegree < n := by
      rw [← hn, hb i hi, natDegree_mul (X_sub_C_ne_zero _) hbi, natDegree_X_sub_C]
      omega
    apply hbi
    refine ih _ lt b r ?_ rfl
    filter_upwards [e] with s hs
    have hne : point s - 1 ≠ 0 := (sub_lt_zero.mpr (sub_lt_self _ (exp_pos _))).ne
    apply mul_left_cancel₀ hne
    rw [mul_sum]
    rw [hr, eval_mul, eval_sub, eval_X, eval_C] at hs
    refine Eq.trans (sum_congr rfl ?_) hs
    intro j hj
    rw [hb j (mem_range.mp hj), eval_mul, eval_sub, eval_X, eval_C, mul_assoc]

/-- A nonnegative summable series whose endpoint gap stays large on a
logarithmic scale satisfies no nontrivial linear ODE with polynomial
coefficients, even with a polynomial right hand side, near x=1. -/
public theorem no_linear_ode {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : Summable u)
    (slow : ∃ k : ℕ, ¬Tendsto (fun s ↦ s ^ k * V u 0 s) atTop (𝓝 0))
    (m : ℕ) (p : ℕ → ℝ[X]) (q : ℝ[X])
    (e : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      ∑ i ∈ range m, (p i).eval x * iteratedDeriv i (series u) x = q.eval x) :
    ∀ i < m, p i = 0 := by
  let b (i : ℕ) := (1 - X)^(m-i) * p i
  let r : ℝ[X] := (∑ i ∈ range m, b i * C (if i = 0 then series u 1 else 0)) - (1-X)^m * q
  have eq : ∀ᶠ s in atTop, ∑ i ∈ range m, (b i).eval (point s) * V u i s =
      r.eval (point s) := by
    filter_upwards [point_tendsto.eventually e] with s he
    have t : 1 - point s = exp (-s) := sub_sub_cancel 1 _
    simp only [V, mul_sub, sum_sub_distrib, r, eval_sub, eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_one, eval_X, t, ← he]
    rw [mul_sum]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have im := (mem_range.mp hi).le
    simp only [b, eval_mul, eval_pow, eval_sub, eval_one, eval_X, t]
    calc
      _ = exp (-s)^(m-i) * exp (-s)^i *
          ((p i).eval (point s) * iteratedDeriv i (series u) (point s)) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel im]
  have zero := polynomial_independent (V u) m
    (fun i ↦ (V_bound hu hs i).trans_tendsto (V_tendsto hu hs))
    (scaled_independent hu hs slow m) b r eq
  have one_X : (1 - X : ℝ[X]) ≠ 0 := by
    simpa only [neg_sub, C_1] using neg_ne_zero.mpr (X_sub_C_ne_zero (1 : ℝ))
  intro i hi
  exact (mul_eq_zero.mp (zero i hi)).resolve_left (pow_ne_zero _ one_X)

end
end MandelbrotArea.Damped
