module

public import MandelbrotArea.QuadTransferCollisionDescentBridge
public import MandelbrotArea.VisitSpacing
public import MandelbrotArea.OptimalMass

/-!
# Pass 56: Unconditional 7/8-Record Derivative Floor (`FirstVisitLoss`), `VisitSpacing.doubling` Gap Visits, and Polynomial Cancellation (`OptimalMass`)

This module combines Pass 54–55's unconditional contraction cap and collision descent chain with
prebuilt `FirstVisitLoss`, `VisitSpacing`, and `OptimalMass`:

1. **Unconditional 7/8-record derivative floor (no `¬Ample c`, via `FirstVisitLoss.record_loss`):**
   - `clearance_ratio_lt_eight_sevenths_of_small_dyn_succ`: for every `InfiniteReturns c`, `0 < R`,
     `clearance c n R`, and `‖dyn c (n + 1)‖ ≤ 1 / 28`, we have `(7 / 8) * R < ‖critical n c‖`.
   - `exists_earlier_within_eight_sevenths_of_small_dyn_succ`: for every `InfiniteReturns c` and
     `n : ℕ`, `‖dyn c (n + 1)‖ ≤ 1 / 28` forces `0 < n ∧ ∃ i < n, ‖critical i c‖ < (8 / 7) * ‖critical n c‖`.
   - `dyn_succ_gt_of_seven_eighths_record`: every `7/8`-record closest return
     (`∀ i < n, (8 / 7) * ‖critical n c‖ ≤ ‖critical i c‖`) satisfies `1 / 28 < ‖dyn c (n + 1)‖`.
2. **Unconditional `VisitSpacing.doubling` gap-visit obstruction (no `¬Ample c`):**
   - `small_dyn_gap_visit_or_recurse`: at every `n` with `‖dyn c (n + 1)‖ ≤ 1 / 28`, Pass 55's
     collision `i < n` satisfies EITHER `‖dyn c (i + 1)‖ < 1 / 32` OR
     `∃ k < n - i, ‖critical k c‖ * ‖dyn c n‖ < 5 / 32`.
   - `descent_terminal_gap_small_visit`: at the terminal step `(n', i)` of Pass 55's descent chain
     (where `1 / 28 < ‖dyn c (i + 1)‖`), the first branch is impossible, forcing unconditionally
     `∃ k < n' - i, ‖critical k c‖ * ‖dyn c n'‖ < 5 / 32`.
3. **Explicit polynomial cancellation on `¬Ample c` & conditional zero-area criterion (`OptimalMass`):**
   - `orbit_separation_poly_cancellation_of_not_ample`: replaces `weights c n` in Pass 54's
     pure critical-orbit cancellation bound with `((n : ℝ) + 1) ^ (Optimal.exponent + 1)`.
   - `infiniteReturns_orbit_separation_poly_noncancellation_null`: explicit polynomial
     conditional planar zero-area criterion.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Renorm.Clear

/-- **Unconditional 7/8 clearance lower bound at small `‖dyn c (n + 1)‖` (no `¬Ample c`):**
Combining `FirstVisitLoss.record_loss` with Pass 54's `clearance_product_lt_of_small_dyn_succ`:
if `InfiniteReturns c`, `0 < R`, `clearance c n R`, and `‖dyn c (n + 1)‖ ≤ 1 / 28`, then
`(7 / 8) * R < ‖critical n c‖`. -/
public theorem clearance_ratio_lt_eight_sevenths_of_small_dyn_succ {c : ℂ} {n : ℕ} {R : ℝ}
    (s : InfiniteReturns c) (hR : 0 < R) (hclear : clearance c n R)
    (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    (7 / 8) * R < ‖critical n c‖ := by
  have hc_front := Visits.orbit_frontier s 0
  have hloss : R - ‖critical n c‖ ≤ 4 * R ^ 2 * ‖dyn c n‖ :=
    Visits.record_loss s.exceptional_mem.1 hc_front hR hclear
  have ⟨hcap, _⟩ := clearance_product_lt_of_small_dyn_succ s hclear hsmall
  have hlt : 4 * R ^ 2 * ‖dyn c n‖ < R / 8 := by
    have hmul : 4 * R * (R * ‖dyn c n‖) < 4 * R * (1 / 32) :=
      mul_lt_mul_of_pos_left hcap (by positivity)
    linarith
  linarith

/-- **Unconditional earlier return within factor `8/7` (no `¬Ample c`):**
For every `InfiniteReturns c` and every `n : ℕ`, if `‖dyn c (n + 1)‖ ≤ 1 / 28`, then
`0 < n` and there exists `i < n` with `‖critical i c‖ < (8 / 7) * ‖critical n c‖`. -/
public theorem exists_earlier_within_eight_sevenths_of_small_dyn_succ {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    0 < n ∧ ∃ i < n, ‖critical i c‖ < (8 / 7) * ‖critical n c‖ := by
  have ⟨hn, _⟩ := exists_earlier_close_to_critical_of_small_dyn_succ s hsmall
  have hcrit_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr (s.no_center n)
  let R : ℝ := (8 / 7) * ‖critical n c‖
  have hR : 0 < R := by positivity
  have hnot_clear : ¬ clearance c n R := by
    intro hclear
    have hlt := clearance_ratio_lt_eight_sevenths_of_small_dyn_succ s hR hclear hsmall
    dsimp only [R] at hlt
    linarith
  unfold clearance at hnot_clear
  push Not at hnot_clear
  exact ⟨hn, hnot_clear⟩

/-- **Unconditional derivative floor at every 7/8-record closest return (no `¬Ample c`):**
If `InfiniteReturns c` and `∀ i < n, (8 / 7) * ‖critical n c‖ ≤ ‖critical i c‖`, then
`1 / 28 < ‖dyn c (n + 1)‖`. -/
public theorem dyn_succ_gt_of_seven_eighths_record {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c)
    (hrec : ∀ i < n, (8 / 7) * ‖critical n c‖ ≤ ‖critical i c‖) :
    1 / 28 < ‖dyn c (n + 1)‖ := by
  by_contra hle
  push Not at hle
  obtain ⟨_, i, hi, hlt⟩ := exists_earlier_within_eight_sevenths_of_small_dyn_succ s hle
  linarith [hrec i hi]

/-- **Unconditional `VisitSpacing.doubling` gap-visit dichotomy (no `¬Ample c`):**
For every `InfiniteReturns c` and `n : ℕ` with `‖dyn c (n + 1)‖ ≤ 1 / 28`, there exists `i < n`
with `‖critical i c‖ * ‖dyn c n‖ < 1 / 32`, `16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖`, AND
EITHER `‖dyn c (i + 1)‖ < 1 / 32` OR `∃ k < n - i, ‖critical k c‖ * ‖dyn c n‖ < 5 / 32`. -/
public theorem small_dyn_gap_visit_or_recurse {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    ∃ i < n,
      ‖critical i c‖ * ‖dyn c n‖ < 1 / 32 ∧
      16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ ∧
      (‖dyn c (i + 1)‖ < 1 / 32 ∨ ∃ k < n - i, ‖critical k c‖ * ‖dyn c n‖ < 5 / 32) := by
  obtain ⟨_, i, hi, _, hcrit_i, hratio⟩ := exists_earlier_dyn_ratio_of_small_dyn_succ s hsmall
  have hdn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (s.nonzero n)
  have hdi_pos : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (s.nonzero i)
  refine ⟨i, hi, hcrit_i, hratio, ?_⟩
  let R : ℝ := 1 / (32 * ‖dyn c n‖)
  have hR : 0 < R := by positivity
  by_cases hclear : clearance c (n - i) (5 * R)
  · left
    have hle_i : ‖critical i c‖ ≤ R := by
      rw [le_div_iff₀ (by positivity : 0 < 32 * ‖dyn c n‖)]
      linarith
    have hsucc_n : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
      rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
    have hle_n : ‖critical n c‖ ≤ R := by
      rw [le_div_iff₀ (by positivity : 0 < 32 * ‖dyn c n‖)]
      linarith
    have hdouble : 2 * ‖dyn c i‖ ≤ ‖dyn c n‖ :=
      Visits.doubling s hR hi hclear hle_i hle_n
    have h32 : 32 * ‖dyn c (i + 1)‖ * ‖dyn c i‖ < ‖dyn c i‖ := by
      have h1 : 16 * ‖dyn c (i + 1)‖ * (2 * ‖dyn c i‖) ≤ 16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ :=
        mul_le_mul_of_nonneg_left hdouble (by positivity)
      linarith
    have h32' : 32 * ‖dyn c (i + 1)‖ < 1 := by
      nlinarith
    linarith
  · right
    unfold clearance at hclear
    push Not at hclear
    obtain ⟨k, hk, hlt⟩ := hclear
    refine ⟨k, hk, ?_⟩
    have h5R : 5 * R * ‖dyn c n‖ = 5 / 32 := by
      dsimp only [R]
      field_simp [hdn_pos.ne']
    have hmul := mul_lt_mul_of_pos_right hlt hdn_pos
    linarith

/-- **Unconditional terminal gap-visit bound on Pass 55's descent chain (no `¬Ample c`):**
For every `InfiniteReturns c` and `n : ℕ` with `‖dyn c (n + 1)‖ ≤ 1 / 28`, there exist
`i < n' ≤ n` such that `‖dyn c (n' + 1)‖ ≤ 1 / 28`, `1 / 28 < ‖dyn c (i + 1)‖`,
`(4 / 7) * ‖dyn c n'‖ < ‖dyn c i‖`, AND `∃ k < n' - i, ‖critical k c‖ * ‖dyn c n'‖ < 5 / 32`. -/
public theorem descent_terminal_gap_small_visit {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    ∃ n' ≤ n, ∃ i < n',
      ‖dyn c (n' + 1)‖ ≤ 1 / 28 ∧
      1 / 28 < ‖dyn c (i + 1)‖ ∧
      (4 / 7) * ‖dyn c n'‖ < ‖dyn c i‖ ∧
      ∃ k < n' - i, ‖critical k c‖ * ‖dyn c n'‖ < 5 / 32 := by
  obtain ⟨len, m, hlen, hm0, hstep, hterm, hjump⟩ := small_dyn_descent_chain s n hsmall
  have hmono : ∀ j ≤ len, m j ≤ m 0 := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hjlt : j < len := Nat.lt_of_succ_le hj
      exact (hstep j hjlt).1.le.trans (ih hjlt.le)
  have hpred_lt : len - 1 < len := Nat.sub_lt hlen Nat.one_pos
  have hpred_succ : len - 1 + 1 = len := Nat.sub_add_cancel hlen
  let n' : ℕ := m (len - 1)
  let i : ℕ := m len
  have hn'_le : n' ≤ n := by
    rw [← hm0]
    exact hmono (len - 1) hpred_lt.le
  have hstep_last := hstep (len - 1) hpred_lt
  rw [hpred_succ] at hstep_last
  obtain ⟨hi_lt, hn'_small, _, hratio⟩ := hstep_last
  have hdn'_pos : 0 < ‖dyn c n'‖ := norm_pos_iff.mpr (s.nonzero n')
  have hdi_pos : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (s.nonzero i)
  have hcrit_i : ‖critical i c‖ * ‖dyn c n'‖ < 1 / 32 := by
    have hsucc_i : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
      rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
    have : 32 * (‖critical i c‖ * ‖dyn c n'‖) * ‖dyn c i‖ < ‖dyn c i‖ := by
      rw [hsucc_i] at hratio
      linarith
    nlinarith
  let R : ℝ := 1 / (32 * ‖dyn c n'‖)
  have hR : 0 < R := by positivity
  have hnot_clear : ¬ clearance c (n' - i) (5 * R) := by
    intro hclear
    have hle_i : ‖critical i c‖ ≤ R := by
      rw [le_div_iff₀ (by positivity : 0 < 32 * ‖dyn c n'‖)]
      linarith
    have hsucc_n' : ‖dyn c (n' + 1)‖ = 2 * ‖critical n' c‖ * ‖dyn c n'‖ := by
      rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
    have hle_n' : ‖critical n' c‖ ≤ R := by
      rw [le_div_iff₀ (by positivity : 0 < 32 * ‖dyn c n'‖)]
      linarith
    have hdouble : 2 * ‖dyn c i‖ ≤ ‖dyn c n'‖ :=
      Visits.doubling s hR hi_lt hclear hle_i hle_n'
    have h32 : 32 * ‖dyn c (i + 1)‖ * ‖dyn c i‖ < ‖dyn c i‖ := by
      have h1 : 16 * ‖dyn c (i + 1)‖ * (2 * ‖dyn c i‖) ≤ 16 * ‖dyn c (i + 1)‖ * ‖dyn c n'‖ :=
        mul_le_mul_of_nonneg_left hdouble (by positivity)
      linarith
    have h32' : 32 * ‖dyn c (i + 1)‖ < 1 := by nlinarith
    linarith
  unfold clearance at hnot_clear
  push Not at hnot_clear
  obtain ⟨k, hk, hlt⟩ := hnot_clear
  have h5R : 5 * R * ‖dyn c n'‖ = 5 / 32 := by
    dsimp only [R]
    field_simp [hdn'_pos.ne']
  have hk_bound : ‖critical k c‖ * ‖dyn c n'‖ < 5 / 32 := by
    have hmul := mul_lt_mul_of_pos_right hlt hdn'_pos
    linarith
  exact ⟨n', hn'_le, i, hi_lt, hn'_small, hterm, hjump, k, hk, hk_bound⟩

/-- **Explicit polynomial dynamical cancellation on `¬Ample c` (`OptimalMass`):**
Replaces `weights c n` in Pass 54's `orbit_separation_cancellation_of_not_ample` with
`((n : ℝ) + 1) ^ (Optimal.exponent + 1)`. -/
public theorem orbit_separation_poly_cancellation_of_not_ample {c : ℂ} {L : ℝ}
    (s : InfiniteReturns c) (hL : 0 < L) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L → ∀ r : ℝ, 0 < r →
      (∀ i < n, r ≤ ‖critical i c - critical n c‖) →
        r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ^ 2 := by
  filter_upwards [orbit_separation_cancellation_of_not_ample s hL hnot] with n hcancel hdyn r hr hsep
  have h1 := hcancel hdyn r hr hsep
  have hmass : weights c n ≤ ((n : ℝ) + 1) ^ (Optimal.exponent + 1) :=
    (Optimal.complex_control c).mass (no_short s n)
  have hw_nonneg : 0 ≤ weights c n := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have hsq : (weights c n) ^ 2 ≤ (((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ^ 2 :=
    pow_le_pow_left₀ hw_nonneg hmass 2
  have hmul : 4096 * ‖critical n c‖ * (weights c n) ^ 2 ≤
      4096 * ‖critical n c‖ * (((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  exact h1.trans hmul

/-- **Conditional planar zero-area criterion (explicit polynomial critical-orbit non-cancellation):** -/
public theorem infiniteReturns_orbit_separation_poly_noncancellation_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ L : ℝ, 0 < L ∧ ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ L ∧ ∃ r : ℝ, 0 < r ∧
          (∀ i < n, r ≤ ‖critical i c - critical n c‖) ∧
          4096 * ‖critical n c‖ * (((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ^ 2 <
            r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  rcases hc with ⟨s, L, hL, hfreq⟩
  refine ⟨s.exceptional_mem.1, ?_⟩
  by_contra hnot
  have hev := orbit_separation_poly_cancellation_of_not_ample s hL hnot
  obtain ⟨n, ⟨hdyn, r, hr, hsep, hgt⟩, hle⟩ := (hfreq.and_eventually hev).exists
  exact not_lt_of_ge (hle hdyn r hr hsep) hgt

end
end MandelbrotArea.Periods
