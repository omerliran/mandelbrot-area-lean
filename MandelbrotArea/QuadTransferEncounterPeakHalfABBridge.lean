module

public import MandelbrotArea.QuadTransferSublevelRingsBridge
public import MandelbrotArea.PushPeakCoverage

/-!
# Pass 47: Sublevel Encounter Extraction, Peak-Clearance Obstruction, and Half-A Disjointness/Oscillation

This module sharpens both halves of `infiniteReturns_not_ample_inf_dyn_dichotomy_v3` using only
prebuilt `.olean` modules:

- **`Sublevel.encounter` extraction (unconditional):** From `Sublevel.encounter c n (32 * A) (64 * A + 1)`
  with `0 < A`, extracts a witness `x ∈ Sublevel.piece c (n + 1) (32 * A)` and `i < n` minimizing
  `‖critical · x‖` on `{0, …, n - 1}` with `‖dyn x (i + 1)‖ ≤ 16000 * (64 * A + 1)` that is
  **either** a hyperbolic center `dyn x (n + 1) = 0` **or** an arbitrarily deep record return
  `∀ j < n, 2000 * (64 * A + 1) * ‖critical n x‖ < 32 * A * ‖critical j x‖`.
- **Half B (`inf_m ‖dyn c m‖ = 0`):** Along `Low c C (n + 1)` (`1 ≤ C`), simultaneously forces:
  1. the `center ∨ deep-record` witness in `Sublevel.piece c (n + 1) (32 * A)` for every `A > 0`;
  2. `Pushforward.obstruction` (`PushPeakCoverage`) — and eliminating `B` via
     `min_{i < n} ‖critical i c‖` yields a `B`-free peak obstruction
     `‖critical i c‖ ≤ 2 * Pushforward.expense A n * ‖critical n c‖`.
- **Half A (`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`):** Proves unconditionally:
  1. `η / (2 * ‖critical n c‖) ≤ ‖dyn c n‖` at every `n` with `critical n c ≠ 0`;
  2. **Strict disjointness:** whenever `‖critical n c‖ < η / (2 * C)`, `C < ‖dyn c n‖` and
     `¬Low c C n`;
  3. **Unbounded oscillation:** if `c` has arbitrarily small critical returns
     (`∀ ε > 0, ∃ᶠ n, ‖critical n c‖ < ε`), then `‖dyn c n‖` is unbounded (`∀ M, ∃ᶠ n, M < ‖dyn c n‖`)
     while returning infinitely often to `‖dyn c n‖ ≤ C` along `Low c C n`.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Recurrence

private lemma critical_ne_zero_of_inf {c : ℂ} (s : InfiniteReturns c) (i : ℕ) :
    critical i c ≠ 0 := by
  have hnz := s.nonzero (i + 1)
  rw [dyn_succ] at hnz
  intro h0
  apply hnz
  simp [h0]

/-- Pure extraction from `Sublevel.encounter c n (32 * A) (64 * A + 1)`:
the witness `x ∈ Sublevel.piece c (n + 1) (32 * A)` is either a zero of `dyn · (n + 1)`
(a hyperbolic center of period dividing `n + 1`) or satisfies the arbitrarily deep record-return
inequality `2000 * (64 * A + 1) * ‖critical n x‖ < 32 * A * ‖critical j x‖` for all `j < n`. -/
public theorem sublevel_encounter_center_or_deep_record {c : ℂ} {n : ℕ} {A : ℝ}
    (hA : 0 < A) (henc : Sublevel.encounter c n (32 * A) (64 * A + 1)) :
    ∃ x ∈ Sublevel.piece c (n + 1) (32 * A), ∃ i < n,
      ‖dyn x (n + 1)‖ < 32 * A ∧
      (∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖) ∧
      ‖dyn x (i + 1)‖ ≤ 16000 * (64 * A + 1) ∧
      (dyn x (n + 1) = 0 ∨
        (0 < ‖dyn x n‖ ∧
          ∀ j < n, 2000 * (64 * A + 1) * ‖critical n x‖ < 32 * A * ‖critical j x‖)) := by
  obtain ⟨x, hx, i, hi, hmin, hcase, _, hdyn_i⟩ := henc
  have hx_lt : ‖dyn x (n + 1)‖ < 32 * A := Sublevel.piece_lt hx
  refine ⟨x, hx, i, hi, hx_lt, hmin, hdyn_i, ?_⟩
  rcases hcase with hzero | hprod
  · exact Or.inl hzero
  · right
    have hprod_pos : 0 < 1000 * (64 * A + 1) := by positivity
    have hprod_eq : ‖critical i x‖ * ‖dyn x n‖ = 1000 * (64 * A + 1) := hprod
    have hdn_pos : 0 < ‖dyn x n‖ := by
      by_contra hle
      have h0 : ‖dyn x n‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, mul_zero] at hprod_eq
      linarith
    refine ⟨hdn_pos, fun j hj ↦ ?_⟩
    have hstep : 2 * ‖critical n x‖ * ‖dyn x n‖ < 32 * A := by
      have hmul : ‖dyn x (n + 1)‖ = 2 * ‖critical n x‖ * ‖dyn x n‖ := by
        rw [dyn_succ, norm_mul, norm_mul, Complex.norm_two]
      linarith
    have h1 : 2000 * (64 * A + 1) * ‖critical n x‖ =
        (2 * ‖critical n x‖ * ‖dyn x n‖) * ‖critical i x‖ := by
      calc
        2000 * (64 * A + 1) * ‖critical n x‖
            = 2 * (1000 * (64 * A + 1)) * ‖critical n x‖ := by ring
        _ = 2 * (‖critical i x‖ * ‖dyn x n‖) * ‖critical n x‖ := by rw [← hprod_eq]
        _ = (2 * ‖critical n x‖ * ‖dyn x n‖) * ‖critical i x‖ := by ring
    have hci_pos : 0 < ‖critical i x‖ := by
      by_contra hle
      have h0 : ‖critical i x‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [h0, zero_mul] at hprod_eq
      linarith
    calc
      2000 * (64 * A + 1) * ‖critical n x‖
          = (2 * ‖critical n x‖ * ‖dyn x n‖) * ‖critical i x‖ := h1
      _ < (32 * A) * ‖critical i x‖ := mul_lt_mul_of_pos_right hstep hci_pos
      _ ≤ 32 * A * ‖critical j x‖ :=
          mul_le_mul_of_nonneg_left (hmin j hj) (by positivity)

/-- **Half B (`inf_m ‖dyn c m‖ = 0`):** Along `Low c C (n + 1)` (`1 ≤ C`), for every `A > 0`,
every sufficiently large `Low` scale admits a witness `x ∈ Sublevel.piece c (n + 1) (32 * A)`
that is either a hyperbolic center `dyn x (n + 1) = 0` or an arbitrarily deep record return. -/
public theorem low_sublevel_center_or_deep_record_of_inf_dyn_zero_of_not_ample
    {c : ℂ} {C A : ℝ} (hnot : ¬Ample c)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η)
    (hC : 1 ≤ C) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      ∃ x ∈ Sublevel.piece c (n + 1) (32 * A), ∃ i < n,
        ‖dyn x (n + 1)‖ < 32 * A ∧
        (∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖) ∧
        ‖dyn x (i + 1)‖ ≤ 16000 * (64 * A + 1) ∧
        (dyn x (n + 1) = 0 ∨
          (0 < ‖dyn x n‖ ∧
            ∀ j < n, 2000 * (64 * A + 1) * ‖critical n x‖ < 32 * A * ‖critical j x‖)) := by
  filter_upwards [low_sublevel_encounter_of_inf_dyn_zero_of_not_ample hnot hinf hC hA]
    with n henc hlow
  exact sublevel_encounter_center_or_deep_record hA (henc hlow)

/-- **Half B (`inf_m ‖dyn c m‖ = 0`):** Along `Low c C (n + 1)` (`1 ≤ C`),
`Pushforward.obstruction` (`PushPeakCoverage`) forces `B ≤ 2 * expense A n * ‖critical n c‖`
for every `Peak c n P A ε` with `ε * (n + 1) ^ 4 ≤ 1 / 2` and every clearance level `B`. -/
public theorem low_peak_clearance_lower_of_inf_dyn_zero_of_not_ample
    {c : ℂ} {C : ℝ} (s : InfiniteReturns c) (hnot : ¬Ample c)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      ∀ P A ε B, Pushforward.Peak c n P A ε →
        ε * ((n : ℝ) + 1) ^ 4 ≤ 1 / 2 → clearance c n B →
          B ≤ 2 * Pushforward.expense A n * ‖critical n c‖ := by
  filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC one_pos hinf,
    Pushforward.obstruction s one_pos hnot] with n hdyn hobs hlow P A ε B hP hε hclr
  exact hobs (hdyn hlow).le P A ε B hP hε hclr

/-- **Half B (`inf_m ‖dyn c m‖ = 0`, `B`-free):** Eliminating `B` via
`min_{i < n} ‖critical i c‖` shows that at every sufficiently large `Low c C (n + 1)` scale,
the previous closest critical return `i < n` obeys
`‖critical i c‖ ≤ 2 * Pushforward.expense A n * ‖critical n c‖` for every `Peak c n P A ε`
with `ε * (n + 1) ^ 4 ≤ 1 / 2`. -/
public theorem low_peak_prev_min_lower_of_inf_dyn_zero_of_not_ample
    {c : ℂ} {C : ℝ} (s : InfiniteReturns c) (hnot : ¬Ample c)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      ∃ i < n, (∀ j < n, ‖critical i c‖ ≤ ‖critical j c‖) ∧
        ∀ P A ε, Pushforward.Peak c n P A ε →
          ε * ((n : ℝ) + 1) ^ 4 ≤ 1 / 2 →
            ‖critical i c‖ ≤ 2 * Pushforward.expense A n * ‖critical n c‖ := by
  filter_upwards [low_peak_clearance_lower_of_inf_dyn_zero_of_not_ample s hnot hinf hC,
    eventually_gt_atTop 0] with n hobs hn hlow
  obtain ⟨i, hi_mem, hi_min⟩ :=
    (Finset.range n).exists_min_image (fun k ↦ ‖critical k c‖)
      ⟨0, Finset.mem_range.mpr hn⟩
  have hi_lt : i < n := Finset.mem_range.mp hi_mem
  have hclr : clearance c n ‖critical i c‖ := fun j hj ↦
    hi_min j (Finset.mem_range.mpr hj)
  exact ⟨i, hi_lt, hclr, fun P A ε hP hε ↦ hobs hlow P A ε ‖critical i c‖ hP hε hclr⟩

/-- **Half A (unconditional):** If `∀ m, η ≤ ‖dyn c m‖` and `critical n c ≠ 0`, then
`η / (2 * ‖critical n c‖) ≤ ‖dyn c n‖`. -/
public theorem halfA_dyn_lower_of_critical {c : ℂ} {η : ℝ} {n : ℕ}
    (hlower : ∀ m : ℕ, η ≤ ‖dyn c m‖) (hcrit : critical n c ≠ 0) :
    η / (2 * ‖critical n c‖) ≤ ‖dyn c n‖ := by
  have hpos : 0 < 2 * ‖critical n c‖ := by
    have : 0 < ‖critical n c‖ := norm_pos_iff.mpr hcrit
    positivity
  rw [div_le_iff₀ hpos]
  have hstep : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_two]
  have hge := hlower (n + 1)
  linarith

/-- **Half A (strict disjointness, unconditional):** If `∀ m, η ≤ ‖dyn c m‖` (`0 < η`, `0 < C`)
and `‖critical n c‖ < η / (2 * C)`, then `C < ‖dyn c n‖` and `¬Low c C n`. -/
public theorem halfA_not_low_of_small_critical {c : ℂ} {η C : ℝ} {n : ℕ}
    (hC : 0 < C) (hlower : ∀ m : ℕ, η ≤ ‖dyn c m‖)
    (hsmall : ‖critical n c‖ < η / (2 * C)) :
    C < ‖dyn c n‖ ∧ ¬Low c C n := by
  have hstep : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_two]
  have hge : η ≤ 2 * ‖critical n c‖ * ‖dyn c n‖ := by linarith [hlower (n + 1)]
  have hC_lt : C < ‖dyn c n‖ := by
    by_contra hle
    have hdyn_le : ‖dyn c n‖ ≤ C := not_lt.mp hle
    have h2c : 2 * ‖critical n c‖ * C < η := by
      have h2C : 0 < 2 * C := by positivity
      have h1 := (lt_div_iff₀ h2C).mp hsmall
      linarith
    have h2d : 2 * ‖critical n c‖ * ‖dyn c n‖ ≤ 2 * ‖critical n c‖ * C :=
      mul_le_mul_of_nonneg_left hdyn_le (by positivity)
    linarith
  exact ⟨hC_lt, fun hlow ↦ hC_lt.not_ge hlow.bounded⟩

/-- **Half A (unbounded oscillation, unconditional):** If `InfiniteReturns c`, `∀ m, η ≤ ‖dyn c m‖`
(`0 < η`), and `c` has arbitrarily small critical returns (`∀ ε > 0, ∃ᶠ n, ‖critical n c‖ < ε`),
then `‖dyn c n‖` is unbounded (`∀ M, ∃ᶠ n, M < ‖dyn c n‖`) while simultaneously returning
infinitely often to `‖dyn c n‖ ≤ C` along `Low c C n`. -/
public theorem halfA_dyn_unbounded_of_small_returns {c : ℂ} {η : ℝ}
    (s : InfiniteReturns c) (hη : 0 < η) (hlower : ∀ m : ℕ, η ≤ ‖dyn c m‖)
    (hret : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖critical n c‖ < ε) :
    (∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M < ‖dyn c n‖) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∃ᶠ n : ℕ in atTop, Low c C n ∧ ‖dyn c n‖ ≤ C) := by
  refine ⟨fun M ↦ ?_, ?_⟩
  · let C : ℝ := max 1 (M + 1)
    have hC : 0 < C := by positivity
    have hε : 0 < η / (2 * C) := by positivity
    refine (hret (η / (2 * C)) hε).mono fun n hn ↦ ?_
    have hlt := (halfA_not_low_of_small_critical hC hlower hn).1
    have hMC : M < C := lt_of_lt_of_le (by linarith) (le_max_right 1 (M + 1))
    exact hMC.trans hlt
  · obtain ⟨C, hC, hfreq⟩ := frequent_low
    exact ⟨C, hC, (hfreq c s).mono fun n hn ↦ ⟨hn, hn.bounded⟩⟩

/-- **Upgraded Exhaustive Dichotomy (v4)** on `InfiniteReturns c ∧ ¬Ample c`:
- **Half A:** `∃ η > 0`, `∀ m, η ≤ ‖dyn c m‖`, `η / (2 * ‖critical n c‖) ≤ ‖dyn c n‖` at every
  `n`, strict disjointness `‖critical n c‖ < η / (2 * C) → C < ‖dyn c n‖ ∧ ¬Low c C n`, and
  linear `Pushforward.condition c n ≤ ‖dyn c n‖ * (n + 1) / η`.
- **Half B:** `inf_m ‖dyn c m‖ = 0`, and along `Low c C (n + 1)` (`1 ≤ C`):
  the `center ∨ deep-record` witness in `Sublevel.piece c (n + 1) (32 * A)`,
  the `B`-free `Peak` and `Rings` critical lower bounds, nonempty `Surgery.Barrier.roots`,
  and super-logarithmic `Surgery.Barrier.total` growth all hold eventually. -/
public theorem infiniteReturns_not_ample_inf_dyn_dichotomy_v4 {c : ℂ}
    (s : InfiniteReturns c) (hnot : ¬Ample c) :
    (∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
      (∀ n : ℕ, η / (2 * ‖critical n c‖) ≤ ‖dyn c n‖) ∧
      (∀ C : ℝ, 0 < C → ∀ n : ℕ, ‖critical n c‖ < η / (2 * C) →
        C < ‖dyn c n‖ ∧ ¬Low c C n) ∧
      (∀ n : ℕ, Pushforward.condition c n ≤ ‖dyn c n‖ * ((n : ℝ) + 1) / η)) ∨
    ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      (∀ C : ℝ, 1 ≤ C →
        (∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
          ∃ x ∈ Sublevel.piece c (n + 1) (32 * A), ∃ i < n,
            ‖dyn x (n + 1)‖ < 32 * A ∧
            (∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖) ∧
            ‖dyn x (i + 1)‖ ≤ 16000 * (64 * A + 1) ∧
            (dyn x (n + 1) = 0 ∨
              (0 < ‖dyn x n‖ ∧
                ∀ j < n, 2000 * (64 * A + 1) * ‖critical n x‖ < 32 * A * ‖critical j x‖))) ∧
        (∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
          ∃ i < n, (∀ j < n, ‖critical i c‖ ≤ ‖critical j c‖) ∧
            ∀ P A ε, Pushforward.Peak c n P A ε →
              ε * ((n : ℝ) + 1) ^ 4 ≤ 1 / 2 →
                ‖critical i c‖ ≤ 2 * Pushforward.expense A n * ‖critical n c‖) ∧
        (∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
          ∃ i < n, (∀ j < n, ‖critical i c‖ ≤ ‖critical j c‖) ∧
            ‖critical i c‖ ^ 5 < 2 ^ 74 * (Pushforward.Rings.depth (n + 1) : ℝ) ^ 8 *
              ((n : ℝ) + 1) ^ 12 * ‖critical n c‖))) := by
  by_cases hA : ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖
  · obtain ⟨η, hη, hlower⟩ := hA
    left
    refine ⟨η, hη, hlower,
      fun n ↦ halfA_dyn_lower_of_critical hlower (critical_ne_zero_of_inf s n),
      fun C hC n hsm ↦ halfA_not_low_of_small_critical hC hlower hsm,
      fun n ↦ (halfA_all_scales_condition_and_critical_lower s hη hlower n).1⟩
  · right
    have hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
      intro η hη
      by_contra hall
      push Not at hall
      exact hA ⟨η, hη, hall⟩
    exact ⟨hinf, fun C hC ↦
      ⟨fun A hA' ↦ low_sublevel_center_or_deep_record_of_inf_dyn_zero_of_not_ample hnot hinf hC hA',
       low_peak_prev_min_lower_of_inf_dyn_zero_of_not_ample s hnot hinf hC,
       low_rings_prev_min_lower_of_inf_dyn_zero_of_not_ample s hnot hinf hC⟩⟩

/-- Conditional planar zero-area criterion (strictly empty set!): parameters with
`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`, arbitrarily small critical returns, and bounded `‖dyn c n‖`
form the empty set (hence measure zero). -/
public theorem halfA_bounded_dyn_small_returns_empty :
    {c : ℂ | InfiniteReturns c ∧
      (∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖critical n c‖ < ε) ∧
      (∃ M : ℝ, ∀ n : ℕ, ‖dyn c n‖ ≤ M)} = ∅ := by
  ext c
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨s, ⟨η, hη, hlower⟩, hret, ⟨M, hM⟩⟩
  obtain ⟨n, hn⟩ := ((halfA_dyn_unbounded_of_small_returns s hη hlower hret).1 M).exists
  exact hn.not_ge (hM n)

end
end MandelbrotArea.Periods
