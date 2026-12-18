module

public import MandelbrotArea
public import MandelbrotArea.Endpoint
import Ray.Multibrot.Tail
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Grönwall series for the Mandelbrot area is not D-finite

The variable x damps the nonnegative summands n bₙ². A linear differential
equation with polynomial coefficients would make the endpoint gap decay
faster than every inverse power of log(1/(1-x)). Ray's cusp lower bound
contradicts this already at the sixth power.

This obstruction concerns the function. It does not imply any arithmetic
classification of the single number obtained at x = 1.
-/

open Filter Finset MeasureTheory Polynomial Real
open scoped Topology

namespace MandelbrotArea
open Damped
noncomputable section

@[expose] public def weight (n : ℕ) : ℝ := n * (b n : ℝ)^2
@[expose] public def F : ℝ → ℝ := series weight

public theorem area_endpoint : volume.real M = π * (1 - F 1) := by
  simp only [area_exact, F, series, weight, one_pow, mul_one]

public lemma weight_nn (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity
public lemma weight_sum : Summable weight := area_hasSum.summable

/-- At x = 1 - 2⁻ᵏ each omitted weight beyond index 2^k contributes
at least half of itself to the endpoint gap. -/
private lemma damped_half {k n : ℕ} (hn : 2^k < n) :
    1 ≤ 2 * (1 - point (k * log 2) ^ n) := by
  let t : ℝ := (2^k : ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hnt : 1 ≤ (n : ℝ) * t := by
    unfold t
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact_mod_cast hn.le
  have hpow : 2 ≤ (1+t)^n :=
    (show (2 : ℝ) ≤ 1 + n * t by linarith).trans (one_add_mul_le_pow (by linarith) n)
  have prod : (1-t)^n * (1+t)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr ht1) (by positivity)) (by nlinarith)
  have h2 := mul_le_mul_of_nonneg_left hpow (pow_nonneg (sub_nonneg.mpr ht1) n)
  rw [point, exp_neg, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  change 1 ≤ 2 * (1 - (1-t)^n)
  linarith

private lemma tail_le_gap (k : ℕ) (hk : 1 ≤ k) :
    areaTail (2^k) ≤ 2 * V weight 0 (k * log 2) := by
  let x := point (k * log 2)
  have logpos : 0 < log 2 := log_pos (by norm_num)
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := point_mem (mul_pos (by exact_mod_cast hk) logpos)
  let tail (n : ℕ) := if 2^k < n then weight n else 0
  have st : Summable tail :=
    weight_sum.of_nonneg_of_le (fun n ↦ by unfold tail; split <;> simp [weight_nn])
      (fun n ↦ by unfold tail; split <;> simp [weight_nn])
  have sp := power_sum weight_nn weight_sum hx
  have le (n : ℕ) : tail n ≤ 2 * (weight n - weight n * x^n) := by
    unfold tail
    split
    · rename_i hn
      have h : 1 ≤ 2 * (1 - x^n) := damped_half hn
      linarith only [mul_le_mul_of_nonneg_left h (weight_nn n)]
    · have := mul_le_of_le_one_right (weight_nn n) (pow_le_one₀ hx.1.le hx.2.le (n := n))
      linarith
  have h := st.tsum_le_tsum le ((weight_sum.sub sp).mul_left 2)
  rw [tsum_mul_left, weight_sum.tsum_sub sp] at h
  simp only [areaTail, ← b_correct, Complex.norm_ratCast, sq_abs, V_zero, series, one_pow,
    mul_one, weight, x, tail] at h ⊢
  exact h

/-- Explicit obstruction to rapid decay in the logarithmic coordinate. -/
public theorem slow_gap :
    ¬Tendsto (fun s ↦ s ^ 6 * V weight 0 s) atTop (𝓝 0) := by
  intro h
  have lp : 0 < log 2 := log_pos (by norm_num)
  have lim := h.comp (tendsto_natCast_atTop_atTop.atTop_mul_const lp)
  have pos : 0 < log 2 ^ 6 / (4 * 10^8 * 3^6) := by positivity
  apply pos.not_ge
  apply ge_of_tendsto lim
  filter_upwards [areaTail_pow_two_ge, eventually_ge_atTop 1] with k hc hk
  have k1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have lower : 1 / (2 * 10^8 * (3 * (k : ℝ))^6) ≤ 2 * V weight 0 (k * log 2) := by
    refine le_trans ?_ (hc.trans (tail_le_gap k hk))
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    linarith
  change log 2 ^ 6 / (4 * 10^8 * 3^6) ≤ (k * log 2)^6 * V weight 0 (k * log 2)
  calc
    _ = (k * log 2)^6 / 2 * (1 / (2 * 10^8 * (3 * (k : ℝ))^6)) := by
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left lower (show 0 ≤ (k * log 2)^6 / 2 by positivity) using 1
      ring

/-- The generating function F(x) = ∑ n bₙ² xⁿ satisfies no nontrivial
linear ODE with real polynomial coefficients on any left neighborhood of 1.
The polynomial right hand side is arbitrary. -/
public theorem no_polynomial_ode (m : ℕ) (p : ℕ → ℝ[X]) (q : ℝ[X])
    (h : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      ∑ i ∈ range m, (p i).eval x * iteratedDeriv i F x = q.eval x) :
    ∀ i < m, p i = 0 :=
  no_linear_ode weight_nn weight_sum ⟨6, slow_gap⟩ m p q h

end
end MandelbrotArea
