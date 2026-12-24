module

public import MandelbrotArea.QuadTransferHalfABPushRadialBridge
public import MandelbrotArea.SublevelAlternative
public import MandelbrotArea.PushRingCoverage
public import MandelbrotArea.PushExitCoverage
public import MandelbrotArea.SurgeryBarrierCoverage

/-!
# Pass 46: Sublevel Encounters, Ring-Clearance Critical Lower Bounds, and Half-A All-Scale Bounds

This module pushes both halves of `infiniteReturns_not_ample_inf_dyn_dichotomy_v2` further using
only prebuilt `.olean` modules:

- **Unconditional on `¬Ample c`:** `Sublevel.alternative` + `Pushforward.score_sequence`
  forces `Sublevel.encounter c n (32 * A) (64 * A + 1)` at every sufficiently large `n` with
  `‖dyn c (n + 1)‖ ≤ A`.
- **Half B (`inf_m ‖dyn c m‖ = 0`):** Along the unconditionally infinite `Low c C (n + 1)`
  subsequence, `‖dyn c (n + 1)‖ → 0` simultaneously forces:
  1. `Sublevel.encounter c n (32 * A) (64 * A + 1)` for every `A > 0`;
  2. `Pushforward.Rings.obstruction` — and eliminating `B` via `min_{i < n} ‖critical i c‖`
     yields a parameter-free 5th-power lower bound on `‖critical n c‖` in terms of the previous
     closest return `min_{i < n} ‖critical i c‖`;
  3. `Pushforward.exit_obstruction` (`exitArea < signal`) whenever `2 * ‖critical n c‖ ≤ B`;
  4. super-logarithmic growth `t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B`
     for every `t > 0`, `B > 0`.
- **Half A (`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`):** Extends Pass 45's linear `Pushforward.condition`
  bound to **every** scale `n` (`condition c n ≤ ‖dyn c n‖ * (n + 1) / η`) and deduces via
  `Pushforward.scale_lower` that `η / (32 * L * (n + 1)) ≤ ‖critical n c‖` whenever `‖dyn c n‖ ≤ L`.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Recurrence

private lemma critical_ne_zero_of_infiniteReturns {c : ℂ} (s : InfiniteReturns c) (i : ℕ) :
    critical i c ≠ 0 := by
  have hnz := s.nonzero (i + 1)
  rw [dyn_succ] at hnz
  intro h0
  apply hnz
  simp [h0]

/-- Unconditionally on `¬Ample c`, for any `A > 0`, every sufficiently large `n` with
`‖dyn c (n + 1)‖ ≤ A` must trigger `Sublevel.encounter c n (32 * A) (64 * A + 1)`. -/
public theorem eventually_sublevel_encounter_of_not_ample {c : ℂ} {A : ℝ}
    (hA : 0 < A) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A →
      Sublevel.encounter c n (32 * A) (64 * A + 1) := by
  have hno : ¬∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A ∧
      ∃ H : ↑components, period H = n + 1 ∧
        score c H ≤ (288 * ‖dyn c (n + 1)‖) ^ 2 :=
    fun h ↦ hnot (Pushforward.score_sequence hA h)
  rw [not_frequently] at hno
  filter_upwards [hno] with n hn hdyn
  rcases Sublevel.alternative hA hdyn with ⟨H, hper, _, hdist⟩ | henc
  · exfalso
    apply hn
    refine ⟨hdyn, H, hper, ?_⟩
    unfold score
    have hnn : 0 ≤ dist c (central H).val * jac H :=
      mul_nonneg dist_nonneg (jac_pos H).le
    have h2 : 2 * ‖dyn c (n + 1)‖ ≤ 288 * ‖dyn c (n + 1)‖ := by
      have : 0 ≤ ‖dyn c (n + 1)‖ := norm_nonneg _
      linarith
    exact pow_le_pow_left₀ hnn (hdist.trans h2) 2
  · exact henc

/-- **Half B (`inf_m ‖dyn c m‖ = 0`):** Along `Low c C (n + 1)`, for every `A > 0`,
`Sublevel.encounter c n (32 * A) (64 * A + 1)` holds at every sufficiently large scale. -/
public theorem low_sublevel_encounter_of_inf_dyn_zero_of_not_ample {c : ℂ} {C A : ℝ}
    (hnot : ¬Ample c)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η)
    (hC : 1 ≤ C) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      Sublevel.encounter c n (32 * A) (64 * A + 1) := by
  filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC hA hinf,
    eventually_sublevel_encounter_of_not_ample hA hnot] with n hdyn henc hlow
  exact henc (hdyn hlow).le

/-- **Half B (`inf_m ‖dyn c m‖ = 0`):** Along `Low c C (n + 1)`, `Pushforward.Rings.obstruction`
forces every clearance level `B > 0` to satisfy
`B ^ 5 < 2 ^ 74 * (depth (n + 1)) ^ 8 * (n + 1) ^ 12 * ‖critical n c‖`. -/
public theorem low_rings_clearance_lower_of_inf_dyn_zero_of_not_ample {c : ℂ} {C : ℝ}
    (s : InfiniteReturns c) (hnot : ¬Ample c)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      ∀ B : ℝ, 0 < B → clearance c n B →
        B ^ 5 < 2 ^ 74 * (Pushforward.Rings.depth (n + 1) : ℝ) ^ 8 *
          ((n : ℝ) + 1) ^ 12 * ‖critical n c‖ := by
  filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC one_pos hinf,
    Pushforward.Rings.obstruction s one_pos hnot] with n hdyn hring hlow B hB hclr
  exact hring (hdyn hlow).le B hB hclr

/-- **Half B (`inf_m ‖dyn c m‖ = 0`, `B`-free):** Eliminating `B` via
`min_{i < n} ‖critical i c‖` shows that at every sufficiently large `Low c C (n + 1)` scale,
the previous closest critical return `i < n` obeys
`‖critical i c‖ ^ 5 < 2 ^ 74 * (depth (n + 1)) ^ 8 * (n + 1) ^ 12 * ‖critical n c‖`. -/
public theorem low_rings_prev_min_lower_of_inf_dyn_zero_of_not_ample {c : ℂ} {C : ℝ}
    (s : InfiniteReturns c) (hnot : ¬Ample c)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      ∃ i < n, (∀ j < n, ‖critical i c‖ ≤ ‖critical j c‖) ∧
        ‖critical i c‖ ^ 5 < 2 ^ 74 * (Pushforward.Rings.depth (n + 1) : ℝ) ^ 8 *
          ((n : ℝ) + 1) ^ 12 * ‖critical n c‖ := by
  filter_upwards [low_rings_clearance_lower_of_inf_dyn_zero_of_not_ample s hnot hinf hC,
    eventually_gt_atTop 0] with n hring hn hlow
  obtain ⟨i, hi_mem, hi_min⟩ :=
    (Finset.range n).exists_min_image (fun k ↦ ‖critical k c‖)
      ⟨0, Finset.mem_range.mpr hn⟩
  have hi_lt : i < n := Finset.mem_range.mp hi_mem
  have hclr : clearance c n ‖critical i c‖ := fun j hj ↦
    hi_min j (Finset.mem_range.mpr hj)
  have hpos : 0 < ‖critical i c‖ :=
    norm_pos_iff.mpr (critical_ne_zero_of_infiniteReturns s i)
  exact ⟨i, hi_lt, hclr, hring hlow ‖critical i c‖ hpos hclr⟩

/-- **Half B (`inf_m ‖dyn c m‖ = 0`):** Along `Low c C (n + 1)`, `Pushforward.exit_obstruction`
forces `exitArea c m (exitRadius B n) < signal B c n m` for every `m > 0` and every clearance
level `B ≥ 2 * ‖critical n c‖`. -/
public theorem low_exit_area_lt_signal_of_inf_dyn_zero_of_not_ample {c : ℂ} {C : ℝ}
    (s : InfiniteReturns c) (hnot : ¬Ample c)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      ∀ B : ℝ, 0 < B → clearance c n B → 2 * ‖critical n c‖ ≤ B →
        ∀ m : ℕ, 0 < m →
          Pushforward.exitArea c m (Pushforward.exitRadius B n) <
            Pushforward.signal B c n m := by
  filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC one_pos hinf,
    Pushforward.exit_obstruction s one_pos hnot] with n hdyn hexit hlow B hB hclr h2 m hm
  exact hexit (hdyn hlow).le B hB hclr h2 m hm

/-- **Half B (`inf_m ‖dyn c m‖ = 0`):** Sharpens `Surgery.Barrier.total → +∞` to
super-logarithmic growth `t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B`
along `Low c C (n + 1)` for every `t > 0` and `B > 0`. -/
public theorem low_barrier_total_log_growth_of_inf_dyn_zero_of_not_ample {c : ℂ} {C t B : ℝ}
    (s : InfiniteReturns c) (hnot : ¬Ample c)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η)
    (hC : 1 ≤ C) (ht : 0 < t) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B := by
  have hbar := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Barrier.obstruction s.exceptional_mem.2 hnot ht hB)
  filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC hB hinf,
    hbar] with n hdyn hobs hlow
  exact hobs (hdyn hlow)

/-- **Half A (`∀ m, η ≤ ‖dyn c m‖`, all scales):** Extends Pass 45's linear condition bound to
every `n : ℕ`, and deduces via `Pushforward.scale_lower` that `η / (32 * L * (n + 1)) ≤ ‖critical n c‖`
whenever `‖dyn c n‖ ≤ L`. -/
public theorem halfA_all_scales_condition_and_critical_lower {c : ℂ} {η : ℝ}
    (s : InfiniteReturns c) (hη : 0 < η) (hlower : ∀ m : ℕ, η ≤ ‖dyn c m‖) (n : ℕ) :
    Pushforward.condition c n ≤ ‖dyn c n‖ * ((n : ℝ) + 1) / η ∧
    ∀ L : ℝ, 0 < L → ‖dyn c n‖ ≤ L →
      η / (32 * L * ((n : ℝ) + 1)) ≤ ‖critical n c‖ := by
  have htot : Pushforward.total n (Pushforward.invDyn c) ≤ ((n : ℝ) + 1) / η := by
    unfold Pushforward.total Pushforward.invDyn
    calc
      ∑ k ∈ Finset.range (n + 1), ‖(dyn c k)⁻¹‖
          ≤ ∑ _k ∈ Finset.range (n + 1), η⁻¹ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_inv]
            exact inv_anti₀ hη (hlower k)
      _ = ((n + 1 : ℕ) : ℝ) * η⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((n : ℝ) + 1) / η := by
            push_cast
            rw [div_eq_mul_inv]
  have hcond : Pushforward.condition c n ≤ ‖dyn c n‖ * ((n : ℝ) + 1) / η := by
    unfold Pushforward.condition
    calc
      ‖dyn c n‖ * Pushforward.total n (Pushforward.invDyn c)
          ≤ ‖dyn c n‖ * (((n : ℝ) + 1) / η) :=
            mul_le_mul_of_nonneg_left htot (norm_nonneg _)
      _ = ‖dyn c n‖ * ((n : ℝ) + 1) / η := by ring
  refine ⟨hcond, fun L hL hdyn ↦ ?_⟩
  have hcondL : Pushforward.condition c n ≤ L * ((n : ℝ) + 1) / η := by
    refine hcond.trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdyn (by positivity)) hη.le
  have hscale := Pushforward.scale_lower s (r := ‖critical n c‖) le_rfl hcondL
  have hden : 0 < 32 * L * ((n : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hden]
  have hmul : 32 * (L * ((n : ℝ) + 1) / η) * ‖critical n c‖ =
      ‖critical n c‖ * (32 * L * ((n : ℝ) + 1)) / η := by ring
  rw [hmul, le_div_iff₀ hη] at hscale
  linarith

/-- **Upgraded Exhaustive Dichotomy (v3)** on `InfiniteReturns c ∧ ¬Ample c`:
- **Half A:** `∃ η > 0`, `∀ m, η ≤ ‖dyn c m‖`, `condition c n ≤ ‖dyn c n‖ * (n + 1) / η` at all
  `n`, and at every `Low c C n` (`1 ≤ C`), `η / (2 * C) ≤ ‖critical n c‖` and
  `condition c n ≤ C * (n + 1) / η`.
- **Half B:** `inf_m ‖dyn c m‖ = 0`, and along the unconditionally infinite `Low c C (n + 1)`
  subsequence (`1 ≤ C`): `Sublevel.encounter c n (32 * A) (64 * A + 1)`,
  the `B`-free 5th-power previous-minimum critical lower bound,
  `(Surgery.Barrier.roots c (n + 1) B).Nonempty` (`1 ≤ B`), and super-logarithmic
  `Surgery.Barrier.total` growth all hold eventually. -/
public theorem infiniteReturns_not_ample_inf_dyn_dichotomy_v3 {c : ℂ}
    (s : InfiniteReturns c) (hnot : ¬Ample c) :
    (∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
      (∀ n : ℕ, Pushforward.condition c n ≤ ‖dyn c n‖ * ((n : ℝ) + 1) / η) ∧
      (∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, Low c C n →
        η / (2 * C) ≤ ‖critical n c‖ ∧ Pushforward.condition c n ≤ C * ((n : ℝ) + 1) / η)) ∨
    ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      (∀ C : ℝ, 1 ≤ C →
        (∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
          Sublevel.encounter c n (32 * A) (64 * A + 1)) ∧
        (∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
          ∃ i < n, (∀ j < n, ‖critical i c‖ ≤ ‖critical j c‖) ∧
            ‖critical i c‖ ^ 5 < 2 ^ 74 * (Pushforward.Rings.depth (n + 1) : ℝ) ^ 8 *
              ((n : ℝ) + 1) ^ 12 * ‖critical n c‖) ∧
        (∀ B : ℝ, 1 ≤ B → ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
          (Surgery.Barrier.roots c (n + 1) B).Nonempty) ∧
        (∀ t B : ℝ, 0 < t → 0 < B → ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
          t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))) := by
  by_cases hA : ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖
  · obtain ⟨η, hη, hlower⟩ := hA
    left
    refine ⟨η, hη, hlower,
      fun n ↦ (halfA_all_scales_condition_and_critical_lower s hη hlower n).1,
      fun C hC n hlow ↦
        ⟨low_critical_lower_of_dyn_lower hC hlower hlow,
         low_condition_linear_of_dyn_lower hη hC hlower hlow⟩⟩
  · right
    have hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
      intro η hη
      by_contra hall
      push Not at hall
      exact hA ⟨η, hη, hall⟩
    exact ⟨hinf, fun C hC ↦
      ⟨fun A hA' ↦ low_sublevel_encounter_of_inf_dyn_zero_of_not_ample hnot hinf hC hA',
       low_rings_prev_min_lower_of_inf_dyn_zero_of_not_ample s hnot hinf hC,
       fun B hB ↦ low_barrier_roots_nonempty_of_inf_dyn_zero_of_not_ample
         s.exceptional_mem.2 hnot hC hB hinf,
       fun t B ht hB ↦ low_barrier_total_log_growth_of_inf_dyn_zero_of_not_ample
         s hnot hinf hC ht hB⟩⟩

/-- Conditional planar zero-area criterion: parameters in `InfiniteReturns` with
`inf_m ‖dyn c m‖ = 0` that avoid `Sublevel.encounter c n (32 * A) (64 * A + 1)` frequently
along `Low c C (n + 1)` have zero planar Lebesgue measure. -/
public theorem infiniteReturns_inf_dyn_zero_no_sublevel_encounter_null (C A : ℝ)
    (hC : 1 ≤ C) (hA : 0 < A) :
    volume {c : ℂ | InfiniteReturns c ∧
      (∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧
        ¬Sublevel.encounter c n (32 * A) (64 * A + 1)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  rcases hc with ⟨hs, hinf, hfreq⟩
  refine ⟨hs.exceptional_mem.1, ?_⟩
  by_contra hnot
  obtain ⟨n, ⟨hlow, hno⟩, henc⟩ :=
    (hfreq.and_eventually
      (low_sublevel_encounter_of_inf_dyn_zero_of_not_ample hnot hinf hC hA)).exists
  exact hno (henc hlow)

/-- Conditional planar zero-area criterion: parameters in `InfiniteReturns` with
`inf_m ‖dyn c m‖ = 0` that exhibit a 5th-power critical drop faster than
`2 ^ 74 * (depth (n + 1)) ^ 8 * (n + 1) ^ 12` frequently along `Low c C (n + 1)` have
zero planar Lebesgue measure. -/
public theorem infiniteReturns_inf_dyn_zero_rapid_critical_drop_null (C : ℝ) (hC : 1 ≤ C) :
    volume {c : ℂ | InfiniteReturns c ∧
      (∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧
        ∃ B : ℝ, 0 < B ∧ clearance c n B ∧
          2 ^ 74 * (Pushforward.Rings.depth (n + 1) : ℝ) ^ 8 *
            ((n : ℝ) + 1) ^ 12 * ‖critical n c‖ ≤ B ^ 5} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  rcases hc with ⟨hs, hinf, hfreq⟩
  refine ⟨hs.exceptional_mem.1, ?_⟩
  by_contra hnot
  obtain ⟨n, ⟨hlow, B, hB, hclr, hle⟩, hlt⟩ :=
    (hfreq.and_eventually
      (low_rings_clearance_lower_of_inf_dyn_zero_of_not_ample hs hnot hinf hC)).exists
  exact hle.not_gt (hlt hlow B hB hclr)

end
end MandelbrotArea.Periods
