module

public import MandelbrotArea.QuadTransferOptimalSegmentGapBridge
public import MandelbrotArea.DerivativeSeries
import Mathlib.Analysis.PSeries

/-!
# Pass 58: Rational Two-Sided Terminal Pinch (`Optimal.at_two`), Subpolynomial `deriv`/`dyn` Infinitely Often (`ComplexDivergence`), and Degree-8 Cancellation

This module combines Pass 56–57 with prebuilt `OptimalPowers`, `DerivativeSeries`, and
`ComplexDivergence` (prebuilt `.olean` imports only):

1. **Unconditional rational two-sided pinch (no `¬Ample c`, via `Optimal.at_two`):**
   - `small_dyn_rational_gap_or_pinch`: eliminates `Optimal.exponent` from Pass 57's dichotomy,
     giving at every `n` with `‖dyn c (n + 1)‖ ≤ 1 / 28` either a `1 / 78` gap collision
     `∃ j < n - i, ‖critical j c - critical n c‖ * ‖dyn c n‖ < 1 / 78` OR
     `‖dyn c i‖ < (27 / 4) * ‖dyn c n‖ ∧ ‖dyn c (i + 1)‖ < 27 / 64`.
   - `descent_terminal_rational_pinch`: at the terminal step `(n', i)` of Pass 55's descent chain,
     either a `1 / 78` gap collision OR the exact rational two-sided pinch
     `(4 / 7) * ‖dyn c n'‖ < ‖dyn c i‖ < (27 / 4) * ‖dyn c n'‖` and
     `1 / 28 < ‖dyn c (i + 1)‖ < 27 / 64`.
2. **Unconditional subpolynomial `‖deriv (critical n) c‖` & `‖dyn c n‖` infinitely often (no `¬Ample c`):**
   - `infiniteReturns_frequently_deriv_subpoly`: for every `InfiniteReturns c`, `C > 0`, and
     `1 < p`, infinitely many `n` satisfy `‖deriv (critical n) c‖ < C * ((n : ℝ) + 1) ^ p`.
   - `infiniteReturns_frequently_dyn_subpoly`: for every `InfiniteReturns c`, `C > 0`, and
     `1 < p`, infinitely many `n` satisfy `‖dyn c n‖ < C * ((n : ℝ) + 1) ^ p`.
   - `infiniteReturns_response_tail_unbounded`: for every `InfiniteReturns c`, `m : ℕ`, and
     `M : ℝ`, some `n ≥ m` has response-sum tail `> M`.
3. **Explicit integer degree-8 dynamical cancellation on `¬Ample c` & conditional zero-area criterion:**
   - `orbit_separation_deg8_cancellation_of_not_ample`: via `Optimal.exponent_lt`, replaces
     `(((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ^ 2` with `((n : ℝ) + 1) ^ 8`.
   - `infiniteReturns_orbit_separation_deg8_noncancellation_null`: integer degree-8 critical-orbit
     conditional planar zero-area criterion.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Renorm.Clear

/-- **Unconditional rational `1 / 78` gap-collision OR `(27/4, 27/64)` ratio cap (no `¬Ample c`):** -/
public theorem small_dyn_rational_gap_or_pinch {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    ∃ i < n,
      ‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78 ∧
      16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ ∧
      ((∃ j < n - i, ‖critical j c - critical n c‖ * ‖dyn c n‖ < 1 / 78) ∨
        (‖dyn c i‖ < (27 / 4) * ‖dyn c n‖ ∧ ‖dyn c (i + 1)‖ < 27 / 64)) := by
  obtain ⟨i, hi, hdiff, hratio, hdisj⟩ := small_dyn_sharp_gap_or_bounded_ratio s hsmall
  refine ⟨i, hi, hdiff, hratio, ?_⟩
  rcases hdisj with hgap | ⟨h1, h2⟩
  · exact Or.inl hgap
  · rw [Optimal.at_two] at h1 h2
    exact Or.inr ⟨h1, by linarith⟩

/-- **Unconditional rational two-sided terminal descent-chain pinch (no `¬Ample c`):**
At the terminal step `(n', i)` of Pass 55's descent chain, either there is a sharp `1 / 78`
gap collision `j < n' - i`, or both `‖dyn c i‖ / ‖dyn c n'‖ ∈ (4 / 7, 27 / 4)` and
`‖dyn c (i + 1)‖ ∈ (1 / 28, 27 / 64)`. -/
public theorem descent_terminal_rational_pinch {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    ∃ n' ≤ n, ∃ i < n',
      ‖dyn c (n' + 1)‖ ≤ 1 / 28 ∧
      (∃ k < n' - i, ‖critical k c‖ * ‖dyn c n'‖ < 5 / 32) ∧
      ((∃ j < n' - i, ‖critical j c - critical n' c‖ * ‖dyn c n'‖ < 1 / 78) ∨
        ((4 / 7) * ‖dyn c n'‖ < ‖dyn c i‖ ∧ ‖dyn c i‖ < (27 / 4) * ‖dyn c n'‖ ∧
          1 / 28 < ‖dyn c (i + 1)‖ ∧ ‖dyn c (i + 1)‖ < 27 / 64)) := by
  obtain ⟨n', hn', i, hi, hsm, hterm, hjump, hgap532, hdisj⟩ :=
    descent_terminal_sharp_gap_or_bounded_ratio s hsmall
  refine ⟨n', hn', i, hi, hsm, hgap532, ?_⟩
  rcases hdisj with hgap | ⟨h1, h2⟩
  · exact Or.inl hgap
  · rw [Optimal.at_two] at h1 h2
    exact Or.inr ⟨hjump, h1, hterm, by linarith⟩

/-- **Unconditional subpolynomial `‖deriv (critical n) c‖` infinitely often (no `¬Ample c`):**
For every `InfiniteReturns c`, `C > 0`, and `1 < p`, infinitely many `n : ℕ` satisfy
`‖deriv (critical n) c‖ < C * ((n : ℝ) + 1) ^ p`. -/
public theorem infiniteReturns_frequently_deriv_subpoly {c : ℂ} {C p : ℝ}
    (s : InfiniteReturns c) (hC : 0 < C) (hp : 1 < p) :
    ∃ᶠ n : ℕ in atTop, ‖deriv (critical n) c‖ < C * ((n : ℝ) + 1) ^ p := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hnot_sum : ¬ Summable (SummableOrbit.response c) := (divergence s).2
  have hp_sum : Summable (fun n : ℕ ↦ C⁻¹ * (((n + 1 : ℕ) : ℝ) ^ p)⁻¹) := by
    have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have h2 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    exact h2.mul_left C⁻¹
  apply hnot_sum
  refine Summable.of_norm_bounded_eventually hp_sum ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hnot] with n hn
  push Not at hn
  have hpos : 0 < C * ((n : ℝ) + 1) ^ p := by positivity
  rw [Real.norm_of_nonneg (SummableOrbit.response_pos c n).le, SummableOrbit.response]
  have hle : C * (((n + 1 : ℕ) : ℝ) ^ p) ≤ 1 + ‖deriv (critical n) c‖ := by
    push_cast
    linarith
  have hinv := inv_anti₀ (by positivity : 0 < C * (((n + 1 : ℕ) : ℝ) ^ p)) hle
  simpa [mul_inv, mul_comm] using hinv

/-- **Unconditional subpolynomial `‖dyn c n‖` infinitely often (no `¬Ample c`):**
For every `InfiniteReturns c`, `C > 0`, and `1 < p`, infinitely many `n : ℕ` satisfy
`‖dyn c n‖ < C * ((n : ℝ) + 1) ^ p`. -/
public theorem infiniteReturns_frequently_dyn_subpoly {c : ℂ} {C p : ℝ}
    (s : InfiniteReturns c) (hC : 0 < C) (hp : 1 < p) :
    ∃ᶠ n : ℕ in atTop, ‖dyn c n‖ < C * ((n : ℝ) + 1) ^ p := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  have hnot_sum : ¬ Summable (fun n : ℕ ↦ ‖(dyn c n)⁻¹‖) := (divergence s).1
  have hp_sum : Summable (fun n : ℕ ↦ C⁻¹ * (((n + 1 : ℕ) : ℝ) ^ p)⁻¹) := by
    have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have h2 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    exact h2.mul_left C⁻¹
  apply hnot_sum
  refine Summable.of_norm_bounded_eventually hp_sum ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hnot] with n hn
  push Not at hn
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv]
  have hle : C * (((n + 1 : ℕ) : ℝ) ^ p) ≤ ‖dyn c n‖ := by
    push_cast
    exact hn
  have hinv := inv_anti₀ (by positivity : 0 < C * (((n + 1 : ℕ) : ℝ) ^ p)) hle
  simpa [mul_inv, mul_comm] using hinv

/-- **Unconditional unbounded response-sum tails (no `¬Ample c`):**
For every `InfiniteReturns c`, `m : ℕ`, and `M : ℝ`, there exists `n ≥ m` with
`M < (∑ i ∈ Finset.range (n + 1), SummableOrbit.response c i) - (∑ i ∈ Finset.range (m + 1), SummableOrbit.response c i)`. -/
public theorem infiniteReturns_response_tail_unbounded {c : ℂ}
    (s : InfiniteReturns c) (m : ℕ) (M : ℝ) :
    ∃ n ≥ m,
      M < (∑ i ∈ Finset.range (n + 1), SummableOrbit.response c i) -
        (∑ i ∈ Finset.range (m + 1), SummableOrbit.response c i) := by
  have htend := large_response s
  have hev := htend.eventually (eventually_gt_atTop
    (M + ∑ i ∈ Finset.range (m + 1), SummableOrbit.response c i))
  obtain ⟨k, hk_gt, hk_ge⟩ := (hev.and (eventually_ge_atTop (m + 1))).exists
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos m) hk_ge)) with
    ⟨n, rfl⟩
  refine ⟨n, Nat.succ_le_succ_iff.mp hk_ge, by linarith⟩

/-- **Explicit integer degree-8 dynamical cancellation on `¬Ample c`:**
Using `Optimal.exponent_lt : Optimal.exponent < 3`, simplifies Pass 56's polynomial cancellation
bound to `r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤ 4096 * ‖critical n c‖ * ((n : ℝ) + 1) ^ 8`. -/
public theorem orbit_separation_deg8_cancellation_of_not_ample {c : ℂ} {L : ℝ}
    (s : InfiniteReturns c) (hL : 0 < L) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L → ∀ r : ℝ, 0 < r →
      (∀ i < n, r ≤ ‖critical i c - critical n c‖) →
        r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
          4096 * ‖critical n c‖ * ((n : ℝ) + 1) ^ 8 := by
  filter_upwards [orbit_separation_poly_cancellation_of_not_ample s hL hnot] with n hpoly hdyn r hr hsep
  have h1 := hpoly hdyn r hr hsep
  have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hexp_le : Optimal.exponent + 1 ≤ (4 : ℝ) := by linarith [Optimal.exponent_lt]
  have hrpow : ((n : ℝ) + 1) ^ (Optimal.exponent + 1) ≤ ((n : ℝ) + 1) ^ (4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp_le
  have h4 : ((n : ℝ) + 1) ^ (4 : ℝ) = ((n : ℝ) + 1) ^ (4 : ℕ) := Real.rpow_natCast _ 4
  have hsq : (((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ^ 2 ≤ ((n : ℝ) + 1) ^ 8 := by
    have hnonneg : 0 ≤ ((n : ℝ) + 1) ^ (Optimal.exponent + 1) := by positivity
    have h2 := pow_le_pow_left₀ hnonneg (hrpow.trans_eq h4) 2
    simpa [← pow_mul] using h2
  have hmul : 4096 * ‖critical n c‖ * (((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ^ 2 ≤
      4096 * ‖critical n c‖ * ((n : ℝ) + 1) ^ 8 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  exact h1.trans hmul

/-- **Conditional planar zero-area criterion (integer degree-8 critical-orbit non-cancellation):** -/
public theorem infiniteReturns_orbit_separation_deg8_noncancellation_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ L : ℝ, 0 < L ∧ ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ L ∧ ∃ r : ℝ, 0 < r ∧
          (∀ i < n, r ≤ ‖critical i c - critical n c‖) ∧
          4096 * ‖critical n c‖ * ((n : ℝ) + 1) ^ 8 <
            r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  rcases hc with ⟨s, L, hL, hfreq⟩
  refine ⟨s.exceptional_mem.1, ?_⟩
  by_contra hnot
  have hev := orbit_separation_deg8_cancellation_of_not_ample s hL hnot
  obtain ⟨n, ⟨hdyn, r, hr, hsep, hgt⟩, hle⟩ := (hfreq.and_eventually hev).exists
  exact not_lt_of_ge (hle hdyn r hr hsep) hgt

end
end MandelbrotArea.Periods
