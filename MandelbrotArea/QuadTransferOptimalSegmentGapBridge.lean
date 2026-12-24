module

public import MandelbrotArea.QuadTransferRecordLossSpacingBridge
public import MandelbrotArea.OptimalSegment
public import MandelbrotArea.PrecriticalCoverage

/-!
# Pass 57: `Optimal.segment` Gap-Collision Dichotomy, Local Divergence Dichotomy, and `Schottky.Test` Obstruction

This module combines Pass 54–56 with prebuilt `OptimalSegment`, `ComplexDivergence`, and
`PrecriticalCoverage` (all prebuilt `.olean` imports only):

1. **Unconditional `Optimal.segment` × Pass 55 collision (no `¬Ample c`):**
   - `small_dyn_optimal_segment_ratio_bound`: at any `InfiniteReturns c`, `n : ℕ` with
     `‖dyn c (n + 1)‖ ≤ 1 / 28`, Pass 55's collision `i < n` obeys, for EVERY `R > 0` with
     `∀ j < n - i, R ≤ dist (critical j c) (critical n c)`:
     `16 * ‖dyn c (i + 1)‖ < ((R ^ Optimal.share + dist (critical i c) (critical n c) ^ Optimal.share) / R ^ Optimal.share) ^ Optimal.exponent`.
   - `small_dyn_sharp_gap_or_bounded_ratio`: specializing to `R = 1 / (78 * ‖dyn c n‖)` gives
     an **unconditional** dichotomy at every `n` with `‖dyn c (n + 1)‖ ≤ 1 / 28`:
     EITHER `∃ j < n - i, ‖critical j c - critical n c‖ * ‖dyn c n‖ < 1 / 78` (a `1 / 78` gap
     collision around `critical n c`, 12× sharper than Pass 56's `5 / 32` around `0`),
     OR `‖dyn c i‖ < 2 ^ Optimal.exponent * ‖dyn c n‖ ∧ 16 * ‖dyn c (i + 1)‖ < 2 ^ Optimal.exponent`.
   - `descent_terminal_sharp_gap_or_bounded_ratio`: specialization to the terminal step `(n', i)`
     of Pass 55's descent chain, pairing the sharp `1 / 78` gap-collision dichotomy with Pass 56's
     unconditional `5 / 32` gap visit around `0` and `(4 / 7) * ‖dyn c n'‖ < ‖dyn c i‖`.
2. **Unconditional `ComplexDivergence.local_divergence` dichotomy (no `¬Ample c`):**
   - `infiniteReturns_eligible_small_or_large_dyn_dichotomy`: for every `InfiniteReturns c` and
     `ε > 0`, EITHER there are infinitely many `i` with
     `Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ 1 / 28 < ‖dyn c (i + 1)‖`,
     OR the inverse-derivative series over small-derivative `Eligible` returns
     `fun i ↦ if Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ ‖dyn c (i + 1)‖ ≤ 1 / 28 then ‖(dyn c (i + 1))⁻¹‖ else 0`
     is **not summable** (and every active term obeys Pass 54–56's `1 / 78` collision and `8 / 7` earlier visit).
3. **Half-B `Schottky.Test` obstruction & unified package on `¬Ample c`:**
   - `halfB_record_min_schottky_obstruction_of_not_ample`: adds `∀ K > 0, eventually ¬Schottky.Test c n K`
     to Pass 55's Half-B strict record-minimum jump + dynamical cancellation + `PushPeakCoverage.obstruction`.
   - `infiniteReturns_schottky_test_null`: conditional planar zero-area criterion via `PrecriticalCoverage.coverage`.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology Classical

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Renorm.Clear

/-- **Unconditional `Optimal.segment` derivative-ratio cap on Pass 55's collision (no `¬Ample c`):**
At any `InfiniteReturns c` and `n : ℕ` with `‖dyn c (n + 1)‖ ≤ 1 / 28`, Pass 55's collision `i < n`
satisfies, for every `R > 0` with `∀ j < n - i, R ≤ dist (critical j c) (critical n c)`:
`16 * ‖dyn c (i + 1)‖ < ((R ^ Optimal.share + dist (critical i c) (critical n c) ^ Optimal.share) / R ^ Optimal.share) ^ Optimal.exponent`. -/
public theorem small_dyn_optimal_segment_ratio_bound {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    ∃ i < n,
      ‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78 ∧
      16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ ∧
      ∀ R : ℝ, 0 < R → (∀ j < n - i, R ≤ dist (critical j c) (critical n c)) →
        16 * ‖dyn c (i + 1)‖ <
          ((R ^ Optimal.share + dist (critical i c) (critical n c) ^ Optimal.share) /
            R ^ Optimal.share) ^ Optimal.exponent := by
  obtain ⟨_, i, hi, hdiff, _, hratio⟩ := exists_earlier_dyn_ratio_of_small_dyn_succ s hsmall
  have hdn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (s.nonzero n)
  refine ⟨i, hi, hdiff, hratio, fun R hR hclear ↦ ?_⟩
  have hseg := Optimal.segment (no_short s n) hi hR hclear
  have hlt : 16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ <
      ((R ^ Optimal.share + dist (critical i c) (critical n c) ^ Optimal.share) /
        R ^ Optimal.share) ^ Optimal.exponent * ‖dyn c n‖ :=
    hratio.trans_le hseg
  exact lt_of_mul_lt_mul_right hlt hdn_pos.le

/-- **Unconditional sharp `1 / 78` gap-collision OR bounded-ratio dichotomy (no `¬Ample c`):**
For every `InfiniteReturns c` and `n : ℕ` with `‖dyn c (n + 1)‖ ≤ 1 / 28`, there exists `i < n`
with `‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78`, `16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖`,
AND EITHER:
- `∃ j < n - i, ‖critical j c - critical n c‖ * ‖dyn c n‖ < 1 / 78`, OR
- `‖dyn c i‖ < (2 : ℝ) ^ Optimal.exponent * ‖dyn c n‖ ∧ 16 * ‖dyn c (i + 1)‖ < (2 : ℝ) ^ Optimal.exponent`. -/
public theorem small_dyn_sharp_gap_or_bounded_ratio {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    ∃ i < n,
      ‖critical i c - critical n c‖ * ‖dyn c n‖ < 1 / 78 ∧
      16 * ‖dyn c (i + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ ∧
      ((∃ j < n - i, ‖critical j c - critical n c‖ * ‖dyn c n‖ < 1 / 78) ∨
        (‖dyn c i‖ < (2 : ℝ) ^ Optimal.exponent * ‖dyn c n‖ ∧
          16 * ‖dyn c (i + 1)‖ < (2 : ℝ) ^ Optimal.exponent)) := by
  obtain ⟨i, hi, hdiff, hratio, hseg_all⟩ := small_dyn_optimal_segment_ratio_bound s hsmall
  have hdn_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (s.nonzero n)
  let R : ℝ := 1 / (78 * ‖dyn c n‖)
  have hR : 0 < R := by positivity
  refine ⟨i, hi, hdiff, hratio, ?_⟩
  by_cases hclear : ∀ j < n - i, R ≤ dist (critical j c) (critical n c)
  · right
    have hdist_lt : dist (critical i c) (critical n c) < R := by
      rw [dist_eq_norm, lt_div_iff₀ (by positivity : 0 < 78 * ‖dyn c n‖)]
      linarith
    have hpow_lt : dist (critical i c) (critical n c) ^ Optimal.share < R ^ Optimal.share :=
      Real.rpow_lt_rpow dist_nonneg hdist_lt Optimal.share_pos
    have hRpow_pos : 0 < R ^ Optimal.share := Real.rpow_pos_of_pos hR Optimal.share
    have hbase_lt :
        (R ^ Optimal.share + dist (critical i c) (critical n c) ^ Optimal.share) /
          R ^ Optimal.share < 2 := by
      rw [div_lt_iff₀ hRpow_pos]
      linarith
    have hbase_nonneg :
        0 ≤ (R ^ Optimal.share + dist (critical i c) (critical n c) ^ Optimal.share) /
          R ^ Optimal.share := by
      have : 0 ≤ dist (critical i c) (critical n c) ^ Optimal.share :=
        Real.rpow_nonneg dist_nonneg Optimal.share
      positivity
    have hexp_lt :
        ((R ^ Optimal.share + dist (critical i c) (critical n c) ^ Optimal.share) /
          R ^ Optimal.share) ^ Optimal.exponent < (2 : ℝ) ^ Optimal.exponent :=
      Real.rpow_lt_rpow hbase_nonneg hbase_lt Optimal.exponent_pos
    have hseg := Optimal.segment (no_short s n) hi hR hclear
    have hdyn_lt : ‖dyn c i‖ < (2 : ℝ) ^ Optimal.exponent * ‖dyn c n‖ :=
      hseg.trans_lt (mul_lt_mul_of_pos_right hexp_lt hdn_pos)
    have h16_lt : 16 * ‖dyn c (i + 1)‖ < (2 : ℝ) ^ Optimal.exponent :=
      (hseg_all R hR hclear).trans hexp_lt
    exact ⟨hdyn_lt, h16_lt⟩
  · left
    push Not at hclear
    obtain ⟨j, hj, hlt⟩ := hclear
    rw [dist_eq_norm] at hlt
    have hRmul : R * ‖dyn c n‖ = 1 / 78 := by
      dsimp only [R]
      field_simp [hdn_pos.ne']
    have hmul := mul_lt_mul_of_pos_right hlt hdn_pos
    exact ⟨j, hj, by linarith⟩

/-- **Unconditional terminal descent-chain sharp gap dichotomy (no `¬Ample c`):**
At the terminal step `(n', i)` of Pass 55's descent chain, pairs `(4 / 7) * ‖dyn c n'‖ < ‖dyn c i‖`
and Pass 56's `5 / 32` gap visit with the sharp `1 / 78` gap-or-bounded-ratio dichotomy. -/
public theorem descent_terminal_sharp_gap_or_bounded_ratio {c : ℂ} {n : ℕ}
    (s : InfiniteReturns c) (hsmall : ‖dyn c (n + 1)‖ ≤ 1 / 28) :
    ∃ n' ≤ n, ∃ i < n',
      ‖dyn c (n' + 1)‖ ≤ 1 / 28 ∧
      1 / 28 < ‖dyn c (i + 1)‖ ∧
      (4 / 7) * ‖dyn c n'‖ < ‖dyn c i‖ ∧
      (∃ k < n' - i, ‖critical k c‖ * ‖dyn c n'‖ < 5 / 32) ∧
      ((∃ j < n' - i, ‖critical j c - critical n' c‖ * ‖dyn c n'‖ < 1 / 78) ∨
        (‖dyn c i‖ < (2 : ℝ) ^ Optimal.exponent * ‖dyn c n'‖ ∧
          16 * ‖dyn c (i + 1)‖ < (2 : ℝ) ^ Optimal.exponent)) := by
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
  have hn'_le : n' ≤ n := by rw [← hm0]; exact hmono (len - 1) hpred_lt.le
  have hstep_last := hstep (len - 1) hpred_lt
  rw [hpred_succ] at hstep_last
  obtain ⟨hi_lt, hn'_small, hdiff, hratio⟩ := hstep_last
  have hdn'_pos : 0 < ‖dyn c n'‖ := norm_pos_iff.mpr (s.nonzero n')
  have hdi_pos : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (s.nonzero i)
  -- 5/32 gap visit via VisitSpacing.doubling (same as Pass 56)
  have hgap532 : ∃ k < n' - i, ‖critical k c‖ * ‖dyn c n'‖ < 5 / 32 := by
    have hcrit_i : ‖critical i c‖ * ‖dyn c n'‖ < 1 / 32 := by
      have hsucc_i : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
        rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
      have : 32 * (‖critical i c‖ * ‖dyn c n'‖) * ‖dyn c i‖ < ‖dyn c i‖ := by
        rw [hsucc_i] at hratio; linarith
      nlinarith
    let R0 : ℝ := 1 / (32 * ‖dyn c n'‖)
    have hR0 : 0 < R0 := by positivity
    have hnot_clear : ¬ clearance c (n' - i) (5 * R0) := by
      intro hclear
      have hle_i : ‖critical i c‖ ≤ R0 := by
        rw [le_div_iff₀ (by positivity : 0 < 32 * ‖dyn c n'‖)]; linarith
      have hsucc_n' : ‖dyn c (n' + 1)‖ = 2 * ‖critical n' c‖ * ‖dyn c n'‖ := by
        rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
      have hle_n' : ‖critical n' c‖ ≤ R0 := by
        rw [le_div_iff₀ (by positivity : 0 < 32 * ‖dyn c n'‖)]; linarith
      have hdouble := Visits.doubling s hR0 hi_lt hclear hle_i hle_n'
      have h32 : 32 * ‖dyn c (i + 1)‖ * ‖dyn c i‖ < ‖dyn c i‖ := by
        have h1 : 16 * ‖dyn c (i + 1)‖ * (2 * ‖dyn c i‖) ≤ 16 * ‖dyn c (i + 1)‖ * ‖dyn c n'‖ :=
          mul_le_mul_of_nonneg_left hdouble (by positivity)
        linarith
      have h32' : 32 * ‖dyn c (i + 1)‖ < 1 := by nlinarith
      linarith
    unfold clearance at hnot_clear
    push Not at hnot_clear
    obtain ⟨k, hk, hlt⟩ := hnot_clear
    have h5R : 5 * R0 * ‖dyn c n'‖ = 5 / 32 := by dsimp only [R0]; field_simp [hdn'_pos.ne']
    exact ⟨k, hk, by linarith [mul_lt_mul_of_pos_right hlt hdn'_pos]⟩
  -- Sharp 1/78 gap OR bounded ratio via Optimal.segment
  let R : ℝ := 1 / (78 * ‖dyn c n'‖)
  have hR : 0 < R := by positivity
  refine ⟨n', hn'_le, i, hi_lt, hn'_small, hterm, hjump, hgap532, ?_⟩
  by_cases hclear : ∀ j < n' - i, R ≤ dist (critical j c) (critical n' c)
  · right
    have hdist_lt : dist (critical i c) (critical n' c) < R := by
      rw [dist_eq_norm, lt_div_iff₀ (by positivity : 0 < 78 * ‖dyn c n'‖)]
      linarith
    have hpow_lt := Real.rpow_lt_rpow dist_nonneg hdist_lt Optimal.share_pos
    have hRpow_pos : 0 < R ^ Optimal.share := Real.rpow_pos_of_pos hR Optimal.share
    have hbase_lt :
        (R ^ Optimal.share + dist (critical i c) (critical n' c) ^ Optimal.share) /
          R ^ Optimal.share < 2 := by
      rw [div_lt_iff₀ hRpow_pos]; linarith
    have hbase_nonneg :
        0 ≤ (R ^ Optimal.share + dist (critical i c) (critical n' c) ^ Optimal.share) /
          R ^ Optimal.share := by
      have : 0 ≤ dist (critical i c) (critical n' c) ^ Optimal.share :=
        Real.rpow_nonneg dist_nonneg Optimal.share
      positivity
    have hexp_lt := Real.rpow_lt_rpow hbase_nonneg hbase_lt Optimal.exponent_pos
    have hseg := Optimal.segment (no_short s n') hi_lt hR hclear
    have hdyn_lt : ‖dyn c i‖ < (2 : ℝ) ^ Optimal.exponent * ‖dyn c n'‖ :=
      hseg.trans_lt (mul_lt_mul_of_pos_right hexp_lt hdn'_pos)
    have h16_lt : 16 * ‖dyn c (i + 1)‖ < (2 : ℝ) ^ Optimal.exponent :=
      lt_of_mul_lt_mul_right (hratio.trans hdyn_lt) hdn'_pos.le
    exact ⟨hdyn_lt, h16_lt⟩
  · left
    push Not at hclear
    obtain ⟨j, hj, hlt⟩ := hclear
    rw [dist_eq_norm] at hlt
    have hRmul : R * ‖dyn c n'‖ = 1 / 78 := by dsimp only [R]; field_simp [hdn'_pos.ne']
    exact ⟨j, hj, by linarith [mul_lt_mul_of_pos_right hlt hdn'_pos]⟩

/-- **Unconditional `Eligible` local-divergence dichotomy (no `¬Ample c`):**
For every `InfiniteReturns c` and every `ε > 0`, EITHER:
- there are infinitely many `i` with `Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ 1 / 28 < ‖dyn c (i + 1)‖`, OR
- `¬ Summable (fun i ↦ if Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ ‖dyn c (i + 1)‖ ≤ 1 / 28 then ‖(dyn c (i + 1))⁻¹‖ else 0)`. -/
public theorem infiniteReturns_eligible_small_or_large_dyn_dichotomy {c : ℂ} {ε : ℝ}
    (s : InfiniteReturns c) (hε : 0 < ε) :
    (∃ᶠ i : ℕ in atTop, Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ 1 / 28 < ‖dyn c (i + 1)‖) ∨
    ¬ Summable (fun i : ℕ ↦
      if Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ ‖dyn c (i + 1)‖ ≤ 1 / 28
      then ‖(dyn c (i + 1))⁻¹‖ else 0) := by
  by_cases hfreq :
      ∃ᶠ i : ℕ in atTop, Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ 1 / 28 < ‖dyn c (i + 1)‖
  · exact Or.inl hfreq
  · right
    rw [Filter.not_frequently, Filter.eventually_atTop] at hfreq
    obtain ⟨N, hN⟩ := hfreq
    let u : ℕ → ℝ := fun i ↦
      (if Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ ‖dyn c (i + 1)‖ ≤ 1 / 28
        then ‖(dyn c (i + 1))⁻¹‖ else 0) +
      (if i < N then ‖(dyn c (i + 1))⁻¹‖ else 0)
    have hnot_u : ¬ Summable u := by
      refine local_divergence s hε fun i hel hcrit ↦ ?_
      by_cases hiN : i < N
      · have h1 : 0 ≤ (if Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ ‖dyn c (i + 1)‖ ≤ 1 / 28
            then ‖(dyn c (i + 1))⁻¹‖ else 0) := by
          split_ifs <;> positivity
        simp only [u, hiN, ite_true]
        linarith
      · push Not at hiN
        have hnot_gt : ¬ (1 / 28 < ‖dyn c (i + 1)‖) := fun hgt ↦ hN i hiN ⟨hel, hcrit, hgt⟩
        push Not at hnot_gt
        have h2 : 0 ≤ (if i < N then ‖(dyn c (i + 1))⁻¹‖ else 0) := by
          split_ifs <;> positivity
        have hcond : Eligible c i ∧ ‖critical i c‖ ≤ ε ∧ ‖dyn c (i + 1)‖ ≤ 1 / 28 :=
          ⟨hel, hcrit, hnot_gt⟩
        simp only [u, hcond, and_self, ite_true]
        linarith
    intro hsum
    have hfin : Summable (fun i : ℕ ↦ if i < N then ‖(dyn c (i + 1))⁻¹‖ else 0) := by
      refine summable_of_ne_finset_zero (s := Finset.range N) fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact ite_eq_right_iff.mpr fun h ↦ (hi h).elim
    exact hnot_u (hsum.add hfin)

/-- **Half-B unified record-minimum jump + cancellation + `PushPeakCoverage` + `Schottky.Test` obstruction:** -/
public theorem halfB_record_min_schottky_obstruction_of_not_ample {c : ℂ} {A K : ℝ}
    (s : InfiniteReturns c) (hA : 0 < A) (hA28 : A ≤ 1 / 28) (hK : 0 < K)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) (hnot : ¬Ample c) :
    ∃ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ A ∧
      (∀ j ≤ n, ‖dyn c (n + 1)‖ < ‖dyn c j‖) ∧
      (0 < n ∧ ∃ i < n,
        16 * ‖dyn c (n + 1)‖ * ‖dyn c n‖ < ‖dyn c i‖ ∧
        32 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 < ‖dyn c i‖) ∧
      (∀ r : ℝ, 0 < r → (∀ i < n, r ≤ ‖critical i c - critical n c‖) →
        r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
          4096 * ‖critical n c‖ * (((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ^ 2) ∧
      ¬Schottky.Test c n K := by
  have hbase := halfB_record_min_jump_cancellation_peak_of_not_ample s hA hA28 hinf hnot
  have hall :
      ∀ᶠ n : ℕ in atTop,
        (‖dyn c (n + 1)‖ ≤ A → ∀ r : ℝ, 0 < r → (∀ i < n, r ≤ ‖critical i c - critical n c‖) →
          r * ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 ≤
            4096 * ‖critical n c‖ * (((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ^ 2) ∧
        ¬Schottky.Test c n K := by
    filter_upwards
      [orbit_separation_poly_cancellation_of_not_ample s hA hnot,
       Schottky.obstruction hnot hK] with n h1 h2
    exact ⟨h1, h2⟩
  refine (hbase.and_eventually hall).mono fun n ⟨⟨hdyn, hstrict, hjump, _, _⟩, hpoly, hsch⟩ ↦ ?_
  exact ⟨hdyn, hstrict, hjump, hpoly hdyn, hsch⟩

/-- **Conditional planar zero-area criterion (`Schottky.Test`):** -/
public theorem infiniteReturns_schottky_test_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ K : ℝ, 0 < K ∧ ∃ᶠ n : ℕ in atTop, Schottky.Test c n K} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  rcases hc with ⟨s, K, hK, hfreq⟩
  exact ⟨s.exceptional_mem.1, Schottky.coverage hK hfreq⟩

end
end MandelbrotArea.Periods
