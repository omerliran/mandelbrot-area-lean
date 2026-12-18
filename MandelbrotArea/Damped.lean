module

public import MandelbrotArea.Decay
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
## Damping a summable nonnegative sequence

At 0 < x < 1 each positive-order derivative of F(x) = ∑ uₙ xⁿ satisfies
(1-x)^j F⁽ʲ⁾(x) ≤ j! (F(1)-F(x)) by the binomial theorem. This supplies
all derivative estimates for the slow endpoint criterion.
-/

open Asymptotics Real Filter Set Finset
open scoped Topology

namespace MandelbrotArea.Damped
noncomputable section

variable (u : ℕ → ℝ)

@[expose] public def series (x : ℝ) : ℝ := ∑' n, u n * x ^ n

private def term (j n : ℕ) (x : ℝ) : ℝ :=
  u n * (n.descFactorial j : ℝ) * x ^ (n - j)

private def D (j : ℕ) (x : ℝ) := ∑' n, term u j n x

private lemma D_zero : D u 0 = series u := by
  ext x
  simp [D, term, series]

variable {u} (hu : ∀ n, 0 ≤ u n) (hs : Summable u)

private lemma binomial {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    (1-x) ^ j * ((n.descFactorial j : ℝ) * x ^ (n-j)) ≤ j.factorial * (1-x^n) := by
  have x0 := hx.1
  have x1 := hx.2
  have t : 0 < 1-x := sub_pos.mpr x1
  by_cases h : j ≤ n
  · let p (i : ℕ) := (1-x)^i * x^(n-i) * (n.choose i : ℝ)
    have pair : ∑ i ∈ ({j,0} : Finset ℕ), p i ≤ ∑ i ∈ range (n+1), p i := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Finset.mem_range]
        omega
      · intro i _ _
        dsimp [p]
        positivity
    have total : ∑ i ∈ range (n+1), p i = 1 := by
      simpa only [sub_add_cancel, one_pow, p] using (add_pow (1-x) x n).symm
    rw [total, sum_pair hj.ne'] at pair
    simp only [p, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      mul_one] at pair
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    calc
      _ = j.factorial * ((1-x)^j * x^(n-j) * (n.choose j : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr pair) (by positivity)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h), Nat.cast_zero, zero_mul, mul_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ x0.le x1.le))

include hu in
private lemma term_nn {x : ℝ} (hx : 0 ≤ x) (j n : ℕ) : 0 ≤ term u j n x := by
  have := hu n
  unfold term
  positivity

include hu in
private lemma scaled_term {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    (1-x)^j * term u j n x ≤ j.factorial * (u n - u n * x^n) := by
  unfold term
  linarith only [mul_le_mul_of_nonneg_left (binomial hx hj n) (hu n)]

include hu in
private lemma term_bound {x r : ℝ} (hx : x ∈ Ioo (0 : ℝ) r) (hr : r < 1) (j n : ℕ) :
    ‖term u j n x‖ ≤ ((j.factorial : ℝ) / (1-r)^j) * u n := by
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hr⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nn hu hx.1.le j n),
    div_mul_eq_mul_div, le_div_iff₀ (pow_pos (sub_pos.mpr hr) _), mul_comm]
  rcases j.eq_zero_or_pos with rfl | hj
  · simpa [term] using mul_le_of_le_one_right (hu n) (pow_le_one₀ hx.1.le hx1.2.le (n := n))
  calc
    _ ≤ (1-x)^j * term u j n x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hr.le)
        (sub_le_sub_left hx.2.le _) _) (term_nn hu hx.1.le j n)
    _ ≤ _ := (scaled_term hu hx1 hj n).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (hu n) (pow_nonneg hx.1.le n)))
        (by positivity))

include hu hs in
private lemma term_sum {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    Summable fun n ↦ term u j n x := by
  obtain ⟨r, hxr, hr⟩ := exists_between hx.2
  exact (hs.mul_left _).of_norm_bounded (term_bound hu ⟨hx.1, hxr⟩ hr j)

include hu hs in
private lemma deriv_D {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    HasDerivAt (D u j) (D u (j+1) x) x := by
  obtain ⟨r, hxr, hr⟩ := exists_between hx.2
  have m : x ∈ Ioo (0 : ℝ) r := ⟨hx.1, hxr⟩
  refine hasDerivAt_tsum_of_isPreconnected (g := term u j) (g' := term u (j+1))
    (hs.mul_left ((↑(j+1).factorial : ℝ) / (1-r)^(j+1))) isOpen_Ioo isPreconnected_Ioo ?_
    (fun n y hy ↦ term_bound hu hy hr (j+1) n) m (term_sum hu hs hx j) m
  intro n y _
  refine ((hasDerivAt_pow (n-j) y).const_mul (u n * (n.descFactorial j : ℝ))).congr_deriv ?_
  rw [term, Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
  ring

include hu hs in
private lemma deriv_eq (j : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv j (series u) x = D u j x := by
  induction j generalizing x with
  | zero => simp [D_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ← (deriv_D hu hs hx j).deriv]
    exact EventuallyEq.deriv_eq <| (isOpen_Ioo.eventually_mem hx).mono fun _ hy ↦ ih hy

include hu hs in
public lemma power_sum {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Summable fun n ↦ u n * x^n := by
  simpa [term] using term_sum hu hs hx 0

include hu hs in
private lemma scaled_D {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {j : ℕ} (hj : 0 < j) :
    (1-x)^j * D u j x ≤ (j.factorial : ℝ) * (series u 1 - series u x) := by
  have h := ((term_sum hu hs hx j).mul_left ((1-x)^j)).tsum_le_tsum
    (scaled_term hu hx hj) ((hs.sub (power_sum hu hs hx)).mul_left (j.factorial : ℝ))
  rw [tsum_mul_left, tsum_mul_left, hs.tsum_sub (power_sum hu hs hx)] at h
  simpa only [D, series, one_pow, mul_one] using h

/-- Approach the endpoint x = 1 in a logarithmic coordinate. -/
@[expose] public def point (s : ℝ) : ℝ := 1 - exp (-s)

public lemma point_mem {s : ℝ} (hp : 0 < s) : point s ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hp)), sub_lt_self _ (exp_pos _)⟩

public lemma point_tendsto : Tendsto point atTop (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun s ↦ sub_lt_self _ (exp_pos _)⟩
  simpa only [sub_zero] using! tendsto_exp_neg_atTop_nhds_zero.const_sub 1

/-- Subtract the endpoint before scaling the derivatives. -/
@[expose] public def V (u : ℕ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  (if j = 0 then series u 1 else 0) -
    exp (-s) ^ j * iteratedDeriv j (series u) (point s)

public lemma V_zero (u : ℕ → ℝ) (s : ℝ) :
    V u 0 s = series u 1 - series u (point s) := by simp [V]

include hu hs in
private lemma V_deriv (j : ℕ) (s : ℝ) (hp : 0 < s) :
    HasDerivAt (V u j) (V u (j+1) s - j * V u j s) s := by
  have hx := point_mem hp
  have he : HasDerivAt (fun x ↦ exp (-x)) (-exp (-s)) s := by
    simpa using (hasDerivAt_id' s).neg.exp
  have dx : HasDerivAt point (exp (-s)) s := by
    simpa only [neg_neg] using! he.const_sub 1
  have dF : HasDerivAt (iteratedDeriv j (series u)) (iteratedDeriv (j+1) (series u) (point s))
      (point s) := by
    rw [deriv_eq hu hs _ hx]
    exact (deriv_D hu hs hx j).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hx).mono fun _ hy ↦ deriv_eq hu hs j hy)
  refine ((((he.fun_pow j).mul (dF.comp s dx)).const_sub
    (if j = 0 then series u 1 else 0))).congr_deriv ?_
  cases j with
  | zero => simp [V, mul_comm]
  | succ j =>
    simp only [Function.comp_apply, V, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      pow_succ, zero_sub]
    ring

include hu hs in
private lemma series_mono {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hxy : x ≤ y) (hy : y ≤ 1) :
    series u x ≤ series u y := by
  have sy : Summable (fun n ↦ u n * y^n) := by
    rcases hy.eq_or_lt with rfl | lt
    · simpa using hs
    · exact power_sum hu hs ⟨hx.1.trans_le hxy, lt⟩
  exact (power_sum hu hs hx).tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy _) (hu i)) sy

include hu hs in
public lemma V_nonneg (s : ℝ) (hp : 0 < s) : 0 ≤ V u 0 s := by
  rw [V_zero]
  exact sub_nonneg.mpr (series_mono hu hs (point_mem hp) (point_mem hp).2.le le_rfl)

include hu hs in
private lemma V_mono : AntitoneOn (V u 0) (Ioi 0) := by
  intro s h t ht hst
  rw [V_zero, V_zero]
  exact sub_le_sub_left (series_mono hu hs (point_mem h)
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hst)) _) (point_mem ht).2.le) _

include hu hs in
public lemma V_tendsto : Tendsto (V u 0) atTop (𝓝 0) := by
  have hp := (tendsto_nhdsWithin_iff.mp point_tendsto).1
  have lim : Tendsto (fun s ↦ series u (point s)) atTop (𝓝 (series u 1)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun s n ↦ u n * point s ^ n) hs
      (fun n ↦ (hp.pow n).const_mul _) ?_
    filter_upwards [eventually_gt_atTop 0] with s h n
    have hx := point_mem h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu n) (pow_nonneg hx.1.le _))]
    exact mul_le_of_le_one_right (hu n) (pow_le_one₀ hx.1.le hx.2.le)
  simpa only [sub_self, ← V_zero] using lim.const_sub (series u 1)

include hu hs in
public lemma V_bound (j : ℕ) : V u j =O[atTop] V u 0 := by
  rcases j.eq_zero_or_pos with rfl | hj
  · exact isBigO_refl _ _
  refine IsBigO.of_bound j.factorial ?_
  filter_upwards [eventually_gt_atTop 0] with s h
  have hx := point_mem h
  have hD : 0 ≤ D u j (point s) := tsum_nonneg (term_nn hu hx.1.le j)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (V_nonneg hu hs s h), V_zero,
    V, ite_eq_right hj.ne', zero_sub, abs_neg, deriv_eq hu hs j hx,
    abs_of_nonneg (mul_nonneg (pow_nonneg (exp_pos _).le _) hD)]
  simpa only [point, sub_sub_cancel] using scaled_D hu hs hx hj

include hu hs in
public theorem scaled_independent
    (slow : ∃ k : ℕ, ¬Tendsto (fun s ↦ s ^ k * V u 0 s) atTop (𝓝 0))
    (m : ℕ) (c : ℕ → ℝ)
    (h : (fun s ↦ ∑ i ∈ range m, c i * V u i s) =O[atTop] fun s ↦ exp (-s)) :
    ∀ i < m, c i = 0 :=
  Decay.independent (V_deriv hu hs) (V_bound hu hs) (V_nonneg hu hs) (V_mono hu hs)
    (V_tendsto hu hs) slow m c h

end
end MandelbrotArea.Damped
