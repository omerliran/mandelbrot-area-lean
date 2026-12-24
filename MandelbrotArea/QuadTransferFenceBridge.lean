module

public import MandelbrotArea.QuadTransferGuidedBridge
public import MandelbrotArea.RimReturnGapSpan
public import MandelbrotArea.RescaleShieldSamples
public import MandelbrotArea.RescaleAbsoluteVisits
public import MandelbrotArea.SignedRescalingNull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bridging `RimReturnGapFence`, `RescaleShieldSamples`, and `RescaleAbsoluteVisits` into `QuadTransferGuidedBridge`

This module links the prebuilt rescaling-gap, proximity-rigidity, and quartic visit-count
machinery directly into the `QuadTransferGuidedBridge` / `FoldScale` framework:

1. **`TwoMinima` separation bounds on `nearVisits` / `nearMirror`**:
   - `card_nearVisits_le_of_twoMinima` & `card_nearMirror_le_of_shielded_twoMinima`:
     combining `Ramified.Landing.FullPull.Gap.separated`, `Ramified.Landing.FullPull.Gap.span`, and `Ramified.Landing.FullPull.Gap.fence` proves that at any `Shielded c n B`
     scale carrying a `TwoMinima c n K i j l` with `T ^ 2 * B ≤ 10 ^ 126 * K ^ 2` and
     `n ≤ m * (Rescaling.gap i j + 1)`, both `nearVisits c n (T * ‖critical n c‖)` and
     `nearMirror c n (T * ‖critical n c‖)` have cardinality at most `m`.
   - `ample_of_frequently_shielded_twoMinima_linear_gap` &
     `infiniteReturns_shielded_twoMinima_linear_gap_null`:
     plugging that bound into `ample_of_frequently_bounded_near_returns` yields zero planar area
     whenever shielded proximity-drop scales carry a linear-gap `TwoMinima`, and forces
     sublinear transition gaps (`m₀ * (Rescaling.gap i j + 1) < n`) on `¬Ample c`.
   - `infiniteReturns_shielded_gain_bounded_twoMinima_ratio_null`:
     lifts `Ramified.Landing.FullPull.Gap.distant` to a zero-area criterion for bounded-ratio `TwoMinima` at shielded
     positive-gain returns.

2. **Unconditional `Guided` proximity rigidity and logarithmic delay floor**:
   - `proximity_rigidity_of_guided` & `gain_succ_lt_of_guided`:
     combining `Guided.shielded` with `Rescaling.Span.length` proves unconditionally (without
     `¬Ample c`) that at every small `Guided c N k L η` scale, `Contacts.gain c (k + 1) < δ`
     and any proximity drop `(1 + δ) * proximity c (k + 1 + m) ≤ proximity c k` forces the
     logarithmic delay floor `Real.log (ε / ‖critical k c‖) / Real.log 6 < m`.
   - `guided_samples_gain_succ_small` & `guided_samples_two_sided_gain_small_of_not_ample`:
     along unconditional `Ramified.Landing.FullPull.Gap.guided_samples`, `Contacts.gain c (k + 1) → 0` holds for every
     `InfiniteReturns c`, while on `¬Ample c` `PhaseFlat.coverage` simultaneously forces
     `Contacts.gain c k → 0`.

3. **Unconditional quartic `nearMirror` bounds & `k`-independent `Weight.term` obstruction**:
   - `card_nearMirror_le_of_guided_protected` & `unconditional_guided_quartic_nearMirror`:
     bridges `Rescaling.VisitsAtScale.protected_count` and `simultaneous` directly to
     `nearMirror`, giving an unconditional uniform constant bound `≤ 81 * M` at radius `3 * B`
     infinitely often for every `InfiniteReturns c`.
   - `protected_guided_weightTerm_obstruction_of_not_ample`:
     at protected `Guided` proximity-drop scales on `¬Ample c`, replaces the linear-in-`k`
     factor in `QuadTransferFoldDuality.active_card_and_small_weightTerm_of_not_ample` by an
     explicit `k`-independent constant `L ^ (2 ^ j) * visitsBound τ 1 * ((1 + 2 * L ^ (2 ^ j)) * stretch (1 - τ)) ^ 4 / 4`.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real BigOperators Classical

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Rescaling
open Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.FoldScale
open MandelbrotArea.Univalent

/-! ### 1. `TwoMinima` separation bounds on `nearVisits` and `nearMirror` -/

/-- By `Ramified.Landing.FullPull.Gap.separated` and `Ramified.Landing.FullPull.Gap.span`, if `n ≤ m * (Rescaling.gap i j + 1)` at a `TwoMinima`
scale with `T * ‖critical n c‖ ≤ ‖critical i c‖`, then there are at most `m` earlier iterates
`r < n` with `‖critical r c‖ < T * ‖critical n c‖`. -/
public theorem card_nearVisits_le_of_twoMinima {c : ℂ} (hna : c ∉ attracting)
    {n i j l m : ℕ} {K T : ℝ} (hK : 1 ≤ K) (Q : TwoMinima c n K i j l)
    (hT : T * ‖critical n c‖ ≤ ‖critical i c‖)
    (hgap : n ≤ m * (Rescaling.gap i j + 1)) :
    ((Finset.range n).filter (fun r ↦ ‖critical r c‖ < T * ‖critical n c‖)).card ≤ m := by
  by_contra hgt
  push Not at hgt
  set I := (Finset.range n).filter (fun r ↦ ‖critical r c‖ < T * ‖critical n c‖)
  obtain ⟨q, hq, hq_ge⟩ := Ramified.Landing.FullPull.Gap.span (i := 0) (p := Rescaling.gap i j + 1) hgt
    (fun _ _ ↦ Nat.zero_le _)
    (fun p hp r hr hpr ↦ Ramified.Landing.FullPull.Gap.separated hna hK Q
      ((Finset.mem_filter.mp hp).2.trans_le hT)
      ((Finset.mem_filter.mp hr).2.trans_le hT) hpr)
  have hq_lt : q < n := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
  omega

/-- Mirror-return version of `card_nearVisits_le_of_twoMinima`, combining `Ramified.Landing.FullPull.Gap.fence` to
eliminate the explicit `‖critical i c‖` comparison at any `Shielded c n B` scale. -/
public theorem card_nearMirror_le_of_shielded_twoMinima {c : ℂ} (hna : c ∉ attracting)
    {n i j l m : ℕ} {B K T : ℝ} (hK : 1 ≤ K) (hsh : Shielded c n B)
    (Q : TwoMinima c n K i j l) (hTB : T ^ 2 * B ≤ 10 ^ 126 * K ^ 2)
    (hgap : n ≤ m * (Rescaling.gap i j + 1)) :
    (nearMirror c n (T * ‖critical n c‖)).card ≤ m := by
  rw [card_nearMirror_eq_card_nearVisits]
  exact card_nearVisits_le_of_twoMinima hna hK Q (Ramified.Landing.FullPull.Gap.fence hsh Q hTB).le hgap

/-- Linear-gap `TwoMinima` coverage: if infinitely often at shielded proximity-drop scales `n`
there is a `TwoMinima c n K i j l` whose transition gap is at least `n / m₀` (with `K` large
enough to fence radius `(1 + L ^ (2 ^ m₀)) * ‖critical n c‖`), then `Ample c`. -/
public theorem ample_of_frequently_shielded_twoMinima_linear_gap {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ (m₀ : ℕ) {K : ℝ}, 1 ≤ K →
      (1 + L ^ (2 ^ m₀ : ℕ)) ^ 2 * B ≤ 10 ^ 126 * K ^ 2 →
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
        ∃ i j l, TwoMinima c n K i j l ∧ n ≤ m₀ * (Rescaling.gap i j + 1)) →
      Ample c := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_bounded_near_returns hδ hB
  refine ⟨L, hL, fun {c} hna m₀ {K} hK hTB hfreq ↦ hamp hna m₀ ?_⟩
  refine hfreq.mono fun n ⟨m, hm, hsh, hdrop, i, j, l, Q, hgap⟩ ↦
    ⟨m, hm, hsh, hdrop, ?_⟩
  exact card_nearVisits_le_of_twoMinima hna hK Q (Ramified.Landing.FullPull.Gap.fence hsh Q hTB).le hgap

/-- Zero-area criterion for `InfiniteReturns` with linear-gap `TwoMinima` at shielded
proximity-drop scales. -/
public theorem infiniteReturns_shielded_twoMinima_linear_gap_null {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (m₀ : ℕ) {K : ℝ}, 1 ≤ K →
      (1 + L ^ (2 ^ m₀ : ℕ)) ^ 2 * B ≤ 10 ^ 126 * K ^ 2 →
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
          (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
          ∃ i j l, TwoMinima c n K i j l ∧ n ≤ m₀ * (Rescaling.gap i j + 1)} = 0 := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_shielded_twoMinima_linear_gap hδ hB
  refine ⟨L, hL, fun m₀ {K} hK hTB ↦ measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null⟩
  exact ⟨hc.1, hamp hc.1.exceptional_mem.2 m₀ hK hTB hc.2⟩

/-- Contrapositive sublinear-gap forcing on `¬Ample c`: at every late shielded proximity-drop
scale, every `TwoMinima c n K i j l` with sufficiently large `K` must have
`m₀ * (Rescaling.gap i j + 1) < n`. -/
public theorem twoMinima_gap_sublinear_of_not_ample {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ (m₀ : ℕ) {K : ℝ}, 1 ≤ K →
      (1 + L ^ (2 ^ m₀ : ℕ)) ^ 2 * B ≤ 10 ^ 126 * K ^ 2 →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n →
        ∀ {i j l : ℕ}, TwoMinima c n K i j l → m₀ * (Rescaling.gap i j + 1) < n := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_shielded_twoMinima_linear_gap hδ hB
  refine ⟨L, hL, fun {c} hna hnot m₀ {K} hK hTB ↦ ?_⟩
  by_contra hno
  rw [Filter.not_eventually] at hno
  apply hnot
  apply hamp hna m₀ hK hTB
  refine hno.mono fun n hn ↦ ?_
  push Not at hn
  obtain ⟨m, hsh, hm, hdrop, i, j, l, Q, hgap⟩ := hn
  exact ⟨m, hm, hsh, hdrop, i, j, l, Q, hgap⟩

/-- Zero-area criterion from `Ramified.Landing.FullPull.Gap.distant`: if infinitely often at shielded bounded-multiplier
positive-gain returns every `TwoMinima c n K i j l` has first minimum at most
`n / 2 + m * (Rescaling.gap i j + 1)`, then `Ample c`, hence zero planar area. -/
public theorem infiniteReturns_shielded_gain_bounded_twoMinima_ratio_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ (A ε B : ℝ) (m : ℕ), 0 < A ∧ 0 < ε ∧
        ∀ K : ℝ, 1 ≤ K →
          ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ ε ≤ Contacts.gain c n ∧
            Shielded c n B ∧
            ∀ i j l, TwoMinima c n K i j l →
              i ≤ n / 2 + m * (Rescaling.gap i j + 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, ε, B, m, hA, hε, hfreq⟩
  refine ⟨hinf, ?_⟩
  by_contra hnot
  obtain ⟨K, hK, _, hdist⟩ := Ramified.Landing.FullPull.Gap.distant hinf.exceptional_mem hnot hA hε B m 1
  obtain ⟨n, ⟨hdyn, hgain, hsh, hbd⟩, hdist_n⟩ := ((hfreq K hK).and_eventually hdist).exists
  obtain ⟨i, j, l, Q, hlt⟩ := hdist_n hdyn hgain hsh
  exact (hbd i j l Q).not_gt hlt

/-! ### 2. Unconditional `Guided` proximity rigidity and logarithmic delay floor -/

/-- Unconditional proximity rigidity at `Guided` scales: for every `δ > 0` and `η ∈ (0, 1)`,
there exists `ε > 0` such that every `Guided c N k L η` scale on `c ∈ exceptional` forbids
a `(1 + δ)`-proximity drop within `m` steps whenever `6 ^ m * ‖critical k c‖ ≤ ε`. -/
public theorem proximity_rigidity_of_guided {δ η : ℝ}
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℂ} {N k m : ℕ} {L : ℝ},
      c ∈ exceptional → Guided c N k L η → 6 ^ m * ‖critical k c‖ ≤ ε →
      proximity c k < (1 + δ) * proximity c (k + 1 + m) := by
  have hB : 1 ≤ 4 * stretch (1 - η) ^ 2 := by
    have h1 : 1 ≤ stretch (1 - η) := Ramified.Landing.FullPull.Gap.stretch_one hη0 hη1
    have hsq : 1 ≤ stretch (1 - η) ^ 2 := one_le_pow₀ h1
    linarith
  obtain ⟨ε, hε, hlen⟩ := Rescaling.Span.length hδ hB
  exact ⟨ε, hε, fun {c} {N} {k} {m} {L} hex hG hsmall ↦ hlen hex hG.shielded hsmall⟩

/-- Unconditional vanishing of `Contacts.gain c (k + 1)` at small `Guided` scales (requiring
neither `¬Ample c` nor any extra recurrence hypothesis). -/
public theorem gain_succ_lt_of_guided {δ η : ℝ}
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℂ} {N k : ℕ} {L : ℝ},
      c ∈ exceptional → Guided c N k L η → ‖critical k c‖ ≤ ε →
      Contacts.gain c (k + 1) < δ := by
  obtain ⟨ε, hε, hrig⟩ := proximity_rigidity_of_guided hδ hη0 hη1
  refine ⟨ε, hε, fun {c} {N} {k} {L} hex hG hsmall ↦ ?_⟩
  have hprox := hrig hex hG (m := 0) (by simpa using hsmall)
  have hp : 0 < proximity c (k + 1) := Contacts.proximity_pos hex.2 (k + 1)
  unfold Contacts.gain
  simp only [Nat.add_sub_cancel]
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
  linarith

/-- Logarithmic delay lower bound for any proximity drop at a `Guided` scale: if
`(1 + δ) * proximity c (k + 1 + m) ≤ proximity c k`, then `ε < 6 ^ m * ‖critical k c‖` and
`Real.log (ε / ‖critical k c‖) / Real.log 6 < m`. -/
public theorem delay_lower_of_guided_proximity_drop {δ η : ℝ}
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℂ} {N k m : ℕ} {L : ℝ},
      c ∈ exceptional → Guided c N k L η →
      (1 + δ) * proximity c (k + 1 + m) ≤ proximity c k →
      ε < 6 ^ m * ‖critical k c‖ ∧
        Real.log (ε / ‖critical k c‖) / Real.log 6 < (m : ℝ) := by
  obtain ⟨ε, hε, hrig⟩ := proximity_rigidity_of_guided hδ hη0 hη1
  refine ⟨ε, hε, fun {c} {N} {k} {m} {L} hex hG hdrop ↦ ?_⟩
  have hgt : ε < 6 ^ m * ‖critical k c‖ := by
    by_contra hle
    push Not at hle
    exact (hrig hex hG hle).not_ge hdrop
  refine ⟨hgt, ?_⟩
  have hck : 0 < ‖critical k c‖ := norm_pos_iff.mpr (LocalSize.no_zero hex.2 k)
  have hdiv : ε / ‖critical k c‖ < (6 : ℝ) ^ m := (div_lt_iff₀ hck).mpr hgt
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlog := Real.log_lt_log (div_pos hε hck) hdiv
  rw [Real.log_pow] at hlog
  exact (div_lt_iff₀ hlog6).mpr hlog

/-- Along unconditional `Ramified.Landing.FullPull.Gap.guided_samples`, every `InfiniteReturns c` parameter has
infinitely many guided scales with arbitrarily small `‖critical k c‖` and arbitrarily small
`Contacts.gain c (k + 1)`. -/
public theorem guided_samples_gain_succ_small :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ η < 1 ∧
      ∀ c : ℂ, InfiniteReturns c → ∀ r δ : ℝ, 0 < r → 0 < δ →
        ∃ᶠ k : ℕ in atTop, ‖critical k c‖ < r ∧ Contacts.gain c (k + 1) < δ ∧
          ∃ n L, Low c A n ∧ Guided c n k L η := by
  obtain ⟨A, η, hA, hη0, hη1, hgs⟩ := Ramified.Landing.FullPull.Gap.guided_samples
  refine ⟨A, η, hA, hη0, hη1, fun c hinf r δ hr hδ ↦ ?_⟩
  obtain ⟨ε, hε, hgain⟩ := gain_succ_lt_of_guided hδ hη0 hη1
  refine (hgs c hinf (min r ε) (lt_min hr hε)).mono ?_
  rintro k ⟨hk, n, L, hlow, hG⟩
  exact ⟨hk.trans_le (min_le_left _ _),
    hgain hinf.exceptional_mem hG (hk.le.trans (min_le_right _ _)), n, L, hlow, hG⟩

/-- Two-sided vanishing of `Contacts.gain` on `¬Ample c`: along `Ramified.Landing.FullPull.Gap.guided_samples`,
both `Contacts.gain c k < δ` (from `PhaseFlat.coverage`) and `Contacts.gain c (k + 1) < δ`
(unconditionally from `gain_succ_lt_of_guided`) hold infinitely often. -/
public theorem guided_samples_two_sided_gain_small_of_not_ample :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ η < 1 ∧
      ∀ c : ℂ, InfiniteReturns c → ¬Ample c → ∀ r δ : ℝ, 0 < r → 0 < δ →
        ∃ᶠ k : ℕ in atTop, ‖critical k c‖ < r ∧
          Contacts.gain c k < δ ∧ Contacts.gain c (k + 1) < δ ∧
          ∃ n L, Low c A n ∧ Guided c n k L η := by
  obtain ⟨A, η, hA, hη0, hη1, hgs⟩ := guided_samples_gain_succ_small
  refine ⟨A, η, hA, hη0, hη1, fun c hinf hnot r δ hr hδ ↦ ?_⟩
  have hno_gain : ∀ᶠ k in atTop, ∀ n L, Guided c n k L η → Contacts.gain c k < δ := by
    by_contra h
    rw [Filter.not_eventually] at h
    apply hnot
    refine PhaseFlat.coverage hinf hη0 hη1 hδ ?_
    refine h.mono fun k hk ↦ ?_
    push Not at hk
    exact hk
  refine ((hgs c hinf r δ hr hδ).and_eventually hno_gain).mono ?_
  rintro k ⟨⟨hk, hg1, n, L, hlow, hG⟩, hg0⟩
  exact ⟨hk, hg0 n L hG, hg1, n, L, hlow, hG⟩

/-! ### 3. Unconditional quartic `nearMirror` bounds & `k`-independent `Weight.term` obstruction -/

/-- Bridging `Rescaling.VisitsAtScale.protected_count` directly to `nearMirror`: at any
`Guided c n k B τ` + `Rescaling.VisitsAtScale.Protected c k R` scale, for every `0 < T` with `T * B ≤ R`,
`(nearMirror c k (T * B)).card ≤ visitsBound τ 1 * T ^ 4`. -/
public lemma card_nearMirror_le_of_guided_protected {c : ℂ} (hinf : InfiniteReturns c)
    {n k : ℕ} {B τ R T : ℝ} (hG : Guided c n k B τ) (hP : Rescaling.VisitsAtScale.Protected c k R)
    (hT : 0 < T) (hTB : T * B ≤ R) :
    ((nearMirror c k (T * B)).card : ℝ) ≤
      visitsBound τ 1 * T ^ 4 := by
  rw [card_nearMirror_eq_card_nearVisits]
  exact Rescaling.VisitsAtScale.protected_count hinf hG hP hT hTB fun i hi ↦
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.le⟩

/-- Relative-radius form of `card_nearMirror_le_of_guided_protected`: using
`‖critical k c‖ ≤ stretch (1 - τ) * B`, for every `C > 0` with `C * stretch (1 - τ) * B ≤ R`,
`(nearMirror c k (C * ‖critical k c‖)).card ≤ visitsBound τ 1 * (C * stretch (1 - τ)) ^ 4`. -/
public lemma card_nearMirror_mul_critical_le_of_guided_protected {c : ℂ} (hinf : InfiniteReturns c)
    {n k : ℕ} {B τ R C : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hG : Guided c n k B τ) (hP : Rescaling.VisitsAtScale.Protected c k R)
    (hC : 0 < C) (hCBR : C * stretch (1 - τ) * B ≤ R) :
    ((nearMirror c k (C * ‖critical k c‖)).card : ℝ) ≤
      visitsBound τ 1 * (C * stretch (1 - τ)) ^ 4 := by
  have hst : 0 < stretch (1 - τ) := lt_of_lt_of_le zero_lt_one (Ramified.Landing.FullPull.Gap.stretch_one hτ0 hτ1)
  have hT : 0 < C * stretch (1 - τ) := mul_pos hC hst
  have hsub : nearMirror c k (C * ‖critical k c‖) ⊆
      nearMirror c k ((C * stretch (1 - τ)) * B) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hr, hlt⟩
    refine Finset.mem_filter.mpr ⟨hr, hlt.trans_le ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hG.size hC.le
  have hcard : ((nearMirror c k (C * ‖critical k c‖)).card : ℝ) ≤
      ((nearMirror c k ((C * stretch (1 - τ)) * B)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (card_nearMirror_le_of_guided_protected hinf hG hP hT hCBR)

/-- **Unconditional quartic `nearMirror` bound for every `InfiniteReturns c`**:
via `Rescaling.VisitsAtScale.simultaneous`, there exist absolute constants `η, κ, M > 0` such
that infinitely often at guided protected scales `k`, `(nearMirror c k (T * B)).card ≤ M * T ^ 4`
for all `0 < T` with `T * B ≤ R`, and in particular `(nearMirror c k (3 * B)).card ≤ 81 * M`. -/
public theorem unconditional_guided_quartic_nearMirror :
    ∃ η κ M : ℝ, 0 < η ∧ 0 < κ ∧
      ∀ c : ℂ, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
        ∃ᶠ k : ℕ in atTop, ‖critical k c‖ < δ ∧
          ∃ n B τ R, (τ = η ∨ τ = κ) ∧ 3 * B ≤ R ∧ R < δ ∧
            Guided c n k B τ ∧ Rescaling.VisitsAtScale.Protected c k R ∧
            ((nearMirror c k (3 * B)).card : ℝ) ≤ 81 * M ∧
            ∀ T : ℝ, 0 < T → T * B ≤ R →
              ((nearMirror c k (T * B)).card : ℝ) ≤ M * T ^ 4 := by
  obtain ⟨η, κ, M, hη, hκ, hsim⟩ := Rescaling.VisitsAtScale.simultaneous
  refine ⟨η, κ, M, hη, hκ, fun c hinf δ hδ ↦ (hsim c hinf δ hδ).mono ?_⟩
  rintro k ⟨hk, n, B, τ, R, hτ, h3B, hR, hG, hP, hcount⟩
  have hT_bd : ∀ T : ℝ, 0 < T → T * B ≤ R →
      ((nearMirror c k (T * B)).card : ℝ) ≤ M * T ^ 4 := fun T hT hTB ↦ by
    rw [card_nearMirror_eq_card_nearVisits]
    exact hcount T hT hTB _ fun i hi ↦
      ⟨Finset.mem_range.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.le⟩
  have h3 : ((nearMirror c k (3 * B)).card : ℝ) ≤ 81 * M := by
    have := hT_bd 3 (by norm_num) h3B
    linarith
  exact ⟨hk, n, B, τ, R, hτ, h3B, hR, hG, hP, h3, hT_bd⟩

/-- **`k`-independent `Weight.term` obstruction at protected `Guided` proximity-drop scales**:
combining `simultaneous_mirror_fold_obstruction_of_not_ample` with
`card_nearMirror_mul_critical_le_of_guided_protected` replaces the linear-in-`k` factor in
`QuadTransferFoldDuality.active_card_and_small_weightTerm_of_not_ample` by the explicit
`k`-independent constant
`L ^ (2 ^ j) * visitsBound τ 1 * ((1 + 2 * L ^ (2 ^ j)) * stretch (1 - τ)) ^ 4 / 4`. -/
public theorem protected_guided_weightTerm_obstruction_of_not_ample {δ τ : ℝ}
    (hδ : 0 < δ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c → ∀ j : ℕ,
      ∀ᶠ k : ℕ in atTop, ∀ {N m : ℕ} {B R : ℝ},
        Guided c N k B τ → Rescaling.VisitsAtScale.Protected c k R →
        (1 + 2 * L ^ (2 ^ j : ℕ)) * stretch (1 - τ) * B ≤ R →
        m ≤ k → (1 + δ) * proximity c (k + 1 + m) ≤ proximity c k →
        ∃ K : Finset ℕ,
          K ⊆ nearMirror c k ((1 + 2 * L ^ (2 ^ j : ℕ)) * ‖critical k c‖) ∧
          K.card = j + 1 ∧
          ∀ i ∈ K,
            Weight.term c k i <
              (L ^ (2 ^ j : ℕ) * visitsBound τ 1 *
                ((1 + 2 * L ^ (2 ^ j : ℕ)) * stretch (1 - τ)) ^ 4 / 4) *
                (‖critical k c‖ / ‖critical i c‖) ^ 4 := by
  have hB : 1 ≤ 4 * stretch (1 - τ) ^ 2 := by
    have h1 : 1 ≤ stretch (1 - τ) := Ramified.Landing.FullPull.Gap.stretch_one hτ0 hτ1
    have hsq : 1 ≤ stretch (1 - τ) ^ 2 := one_le_pow₀ h1
    linarith
  obtain ⟨L, hL, hobs⟩ := simultaneous_mirror_fold_obstruction_of_not_ample hδ hB
  refine ⟨L, hL, fun {c} hinf hnot j ↦ ?_⟩
  filter_upwards [hobs hinf.exceptional_mem.2 hnot j] with k hk
  intro N m B R hG hP hCBR hm hdrop
  obtain ⟨_, K, hKsub, hKcard, hKbd, _⟩ := hk hG.shielded hm hdrop
  refine ⟨K, hKsub, hKcard, fun i hi ↦ ?_⟩
  have hlt := (hKbd i hi).2
  have hCpos : 0 < 1 + 2 * L ^ (2 ^ j : ℕ) := by positivity
  have hcard_le := card_nearMirror_mul_critical_le_of_guided_protected hinf hτ0 hτ1 hG hP hCpos hCBR
  have hLpos : 0 ≤ L ^ (2 ^ j : ℕ) := by positivity
  have hratio_nonneg : 0 ≤ (‖critical k c‖ / ‖critical i c‖) ^ 4 := by positivity
  have hfac : L ^ (2 ^ j : ℕ) *
      ((nearMirror c k ((1 + 2 * L ^ (2 ^ j : ℕ)) * ‖critical k c‖)).card : ℝ) / 4 ≤
      L ^ (2 ^ j : ℕ) * visitsBound τ 1 *
        ((1 + 2 * L ^ (2 ^ j : ℕ)) * stretch (1 - τ)) ^ 4 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hcard_le hLpos
    linarith
  exact hlt.trans_le (mul_le_mul_of_nonneg_right hfac hratio_nonneg)

end
end MandelbrotArea.Periods
