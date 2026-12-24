module

public import MandelbrotArea.QuadTransferKoebeHiddenDynPrefixPigeonholeBridge
public import MandelbrotArea.QuadTransferInteriorDeepReturnBridge
public import MandelbrotArea.QuadTransferSublevelRingsBridge
public import MandelbrotArea.QuadTransferEncounterPeakHalfABBridge
public import MandelbrotArea.QuadTransferHalfABPushRadialBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 145: Cancelled Deep-Return `¬Return.Pass` Dichotomy, Half-A `Pushforward.condition` & Non-`Low` Annular Lock, and Half-B Cancelled Rational-Pinch & Maximal-Disk Center Exclusion on `Periods.hidden`

Building directly on Pass 144 (`QuadTransferKoebeHiddenDynPrefixPigeonholeBridge.lean`):

1. **Original Theorem 1 (`hidden_not_return_pass_deep_return_cancelled_dichotomy`):**
   Unconditionally on `Periods.hidden ∩ InfiniteReturns` (no Half-A / Half-B assumption), for every
   `K > 0`, eventually every deep return `‖critical n c‖ < R₀ / 16` with `‖dyn c (n + 1)‖ ≤ K`
   obeys `‖dyn c (n + 2)‖ ≤ 4 * K`, `¬Return.Pass c (n + 1)`, `1 / 2 < ‖deriv (critical (n + 1)) c‖`,
   and the factor-4 sharpened & `‖critical k c‖`-cancelled dichotomy:
   - either `∃ k < n + 1, ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤ 2 * (n + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖`,
   - or `∃ k < n + 1, ‖dyn c (k + 1)‖ < (128 / R₀ ^ 2) * (n + 1) * ‖dyn c (n + 2)‖ ∧ ‖dyn c k‖ < (2048 / R₀ ^ 2) * (n + 1) * ‖dyn c (n + 2)‖`.

2. **Original Theorem 2 (`hidden_halfA_pigeonhole_condition_and_nonlow_lock`):**
   Fuses Pass 144's `hidden_halfA_annular_pigeonhole_cubic_pinch_sandwich` with
   `halfA_all_scales_condition_and_critical_lower`, `halfA_not_low_of_small_critical`, and
   `halfA_dyn_unbounded_of_small_returns` on Half-A `Periods.hidden ∩ InfiniteReturns`:
   gives explicit linear `Pushforward.condition` caps at both `i` and `i + 1`, the all-scales
   critical lower bound at `i + 1`, and complete `¬Visits.Low c C m` separation across the
   entire annular finset `J` whenever `ρ < η / (2 * C)`.

3. **Original Theorem 3 (`hidden_halfB_rational_pinch_cancelled_and_sublevel_escape_lock`):**
   On Half-B `Periods.hidden ∩ InfiniteReturns`:
   - cancels `‖critical k c‖` in Branch 3 of `not_ample_eventually_rational_pinch_elementary_obstruction`
     using Pass 141's quadratic derivative squeeze to yield
     `‖dyn c k‖ * ‖deriv (critical i) c‖ ^ 2 ≤ (216 / R₀ ^ 2) * i`, and eliminates the
     `deriv (critical i) c = 0` branch at every deep return `i = n + 1` (`‖critical n c‖ ≤ R₀ / 8`);
   - proves that every `Sublevel.piece c (n + 1) (32 * A)` encounter point `x` with
     `dyn x (n + 1) = 0` must lie outside the maximal hidden disk (`R₀ ≤ dist c x`);
   - proves eventual `0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)` along `Low c C (n + 1)`.

4. **Original Theorem 4 (`volume_infiniteReturns_eq_zero_iff_fivefold_cancelled_pinch_cells`):**
   Upgrades Pass 144's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   by equipping Cells 4 & 5 with the cancelled deep-return `¬Return.Pass` dichotomy and Half-B
   `Cluster.mass > 0` / cancelled rational-pinch locks.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenCancelledPinchBridge

noncomputable section

open scoped Topology Real ENNReal Classical
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Expansion
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
open MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge
open MandelbrotArea.QuadTransferMandatoryShellEscapeBridge
open MandelbrotArea.QuadTransferDyadicKoebeChainBridge
open MandelbrotArea.QuadTransferKoebeDensityNullBridge
open MandelbrotArea.QuadTransferKoebeMultiScalePerturbBridge
open MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge
open MandelbrotArea.QuadTransferKoebeCauchyHarnackPeerBridge
open MandelbrotArea.QuadTransferKoebeGainMarginBridge
open MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge
open MandelbrotArea.QuadTransferKoebeHiddenShellPrefixBridge
open MandelbrotArea.QuadTransferKoebeHiddenMarginBarrierBridge
open MandelbrotArea.QuadTransferKoebeHiddenCauchyPrefixBridge
open MandelbrotArea.QuadTransferKoebeHiddenSqueezeWeightBridge
open MandelbrotArea.QuadTransferKoebeHiddenNonSummableBarrierBridge
open MandelbrotArea.QuadTransferKoebeHiddenAnnularShellBridge
open MandelbrotArea.QuadTransferKoebeHiddenDynPrefixPigeonholeBridge

/-- **Original Theorem 1 (Cells 4 & 5 — Unconditional Deep-Return `¬Return.Pass` Cancelled
Dichotomy on `Periods.hidden ∩ InfiniteReturns`):**
Uses Pass 140's `2 / R₀` Cauchy derivative bound and Pass 141's quadratic derivative squeeze
`‖deriv (critical k) c‖ ^ 2 ≤ (128 / R₀ ^ 2) * ‖critical k c‖` to sharpen
`interior_deep_return_not_return_pass_dichotomy` by a factor of 4 and cancel `‖critical k c‖`
out of `‖dyn c (k + 1)‖ = 2 * ‖critical k c‖ * ‖dyn c k‖`. -/
public theorem hidden_not_return_pass_deep_return_cancelled_dichotomy
    {c : ℂ} (hh : c ∈ Periods.hidden) (hinf : Renorm.InfiniteReturns c)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      ‖critical n c‖ < Metric.infDist c Mᶜ / 16 →
      ‖dyn c (n + 1)‖ ≤ K →
      ‖dyn c (n + 2)‖ ≤ 4 * K ∧
      ¬Return.Pass c (n + 1) ∧
      1 / 2 < ‖deriv (critical (n + 1)) c‖ ∧
      ((∃ k < n + 1,
        ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
          2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
      (∃ k < n + 1,
        ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
        ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖)) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  set R₀ := Metric.infDist c Mᶜ
  have hR₀ : 0 < R₀ := hmax.1
  have hsubM : ball c R₀ ⊆ M := hmax.2.1.trans (fun _ hx => interior_subset hx.1)
  have hna : ¬Ample c := (hidden_pointwise_not_ample_and_zero_attracting_density hh).1
  have h4K : 0 < 4 * K := by positivity
  have hnf : ∀ᶠ i : ℕ in atTop, ¬(Return.Pass c i ∧ ‖dyn c (i + 1)‖ ≤ 4 * K) :=
    not_frequently.mp fun hf => hna (Return.from_returns h4K hf)
  have hnf_succ : ∀ᶠ n : ℕ in atTop, ¬(Return.Pass c (n + 1) ∧ ‖dyn c (n + 2)‖ ≤ 4 * K) :=
    (tendsto_add_atTop_nat 1).eventually hnf
  have hcauchy := (hidden_uniform_cauchy_all_orders_and_subexponential hh).2.1
  have hsq := (hidden_zero_free_deriv_squeeze_and_succ_transversality hh).1
  filter_upwards [hnf_succ] with n hnot_pass hdeep hdynK
  have hc_mem : c ∈ ball c R₀ := Metric.mem_ball_self hR₀
  have hcrit_le2 : ‖critical (n + 1) c‖ ≤ 2 := (hmax.2.2.1 c hc_mem (n + 1)).2
  have hdyn_n2 : ‖dyn c (n + 2)‖ ≤ 4 * K := by
    have hstep : ‖dyn c (n + 2)‖ = 2 * ‖critical (n + 1) c‖ * ‖dyn c (n + 1)‖ := by
      rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
    rw [hstep]
    have h1 : 2 * ‖critical (n + 1) c‖ ≤ 4 := by linarith
    have h2 : 2 * ‖critical (n + 1) c‖ * ‖dyn c (n + 1)‖ ≤ 4 * ‖dyn c (n + 1)‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    linarith
  have hnp : ¬Return.Pass c (n + 1) := fun hp => hnot_pass ⟨hp, hdyn_n2⟩
  obtain ⟨hlow, _, hne⟩ := deriv_critical_succ_pinch_of_interior hR₀ hsubM hdeep
  refine ⟨hdyn_n2, hnp, hlow, ?_⟩
  rcases not_return_pass_explicit_tri_dichotomy hinf hnp with
    h0 | ⟨_, k, hk, hdyn⟩ | ⟨_, k, hk, hder⟩
  · exact (hne h0).elim
  · left
    refine ⟨k, hk, ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using hdyn
  · right
    refine ⟨k, hk, ?_, ?_⟩
    · have hcap_k : ‖deriv (critical k) c‖ ≤ 2 / R₀ := hcauchy k
      have hsq_k : ‖deriv (critical k) c‖ ^ 2 ≤ 4 / R₀ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hcap_k 2
        have h2 : (2 / R₀) ^ 2 = 4 / R₀ ^ 2 := by ring
        linarith
      have hsq_low : (1 / 4 : ℝ) < ‖deriv (critical (n + 1)) c‖ ^ 2 := by nlinarith
      have hd_pos : 0 < ‖dyn c (k + 1)‖ := norm_pos_iff.mpr (hinf.nonzero (k + 1))
      have hlhs : ‖dyn c (k + 1)‖ * (1 / 4 : ℝ) <
          ‖dyn c (k + 1)‖ * ‖deriv (critical (n + 1)) c‖ ^ 2 :=
        mul_lt_mul_of_pos_left hsq_low hd_pos
      have hrhs : 8 * (((n + 1 : ℕ) : ℝ)) * ‖dyn c (n + 2)‖ * ‖deriv (critical k) c‖ ^ 2 ≤
          8 * (((n + 1 : ℕ) : ℝ)) * ‖dyn c (n + 2)‖ * (4 / R₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_k (by positivity)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hrhs hder
      have hcomb : ‖dyn c (k + 1)‖ * (1 / 4 : ℝ) <
          8 * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ * (4 / R₀ ^ 2) := by linarith
      have halg : 4 * (8 * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ * (4 / R₀ ^ 2)) =
          (128 / R₀ ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ := by ring
      linarith
    · have hsq_k : ‖deriv (critical k) c‖ ^ 2 ≤ (128 / R₀ ^ 2) * ‖critical k c‖ := hsq k
      have hsq_low : (1 / 4 : ℝ) < ‖deriv (critical (n + 1)) c‖ ^ 2 := by nlinarith
      have hd_pos : 0 < ‖dyn c (k + 1)‖ := norm_pos_iff.mpr (hinf.nonzero (k + 1))
      have hck_pos : 0 < ‖critical k c‖ := norm_pos_iff.mpr (hinf.no_center k)
      have hstep_k : ‖dyn c (k + 1)‖ = 2 * ‖critical k c‖ * ‖dyn c k‖ := by
        rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
      have hlhs : ‖dyn c (k + 1)‖ * (1 / 4 : ℝ) <
          ‖dyn c (k + 1)‖ * ‖deriv (critical (n + 1)) c‖ ^ 2 :=
        mul_lt_mul_of_pos_left hsq_low hd_pos
      have hrhs : 8 * (((n + 1 : ℕ) : ℝ)) * ‖dyn c (n + 2)‖ * ‖deriv (critical k) c‖ ^ 2 ≤
          8 * (((n + 1 : ℕ) : ℝ)) * ‖dyn c (n + 2)‖ * ((128 / R₀ ^ 2) * ‖critical k c‖) :=
        mul_le_mul_of_nonneg_left hsq_k (by positivity)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hrhs hder
      have hcomb : (1 / 2 : ℝ) * ‖dyn c k‖ * ‖critical k c‖ <
          ((1024 / R₀ ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖) * ‖critical k c‖ := by
        have hL : ‖dyn c (k + 1)‖ * (1 / 4 : ℝ) = (1 / 2 : ℝ) * ‖dyn c k‖ * ‖critical k c‖ := by
          rw [hstep_k]; ring
        have hR : 8 * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ * ((128 / R₀ ^ 2) * ‖critical k c‖) =
            ((1024 / R₀ ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖) * ‖critical k c‖ := by ring
        linarith
      have hcancel := lt_of_mul_lt_mul_right hcomb hck_pos.le
      have halg : 2 * ((1024 / R₀ ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖) =
          (2048 / R₀ ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ := by ring
      linarith

/-- **Original Theorem 2 (Cells 4 & 5 — Half-A `Pushforward.condition` Caps, All-Scales Critical
Lower Bound, and Non-`Low` Separation Across Annular Pigeonhole Returns on `Periods.hidden`):** -/
public theorem hidden_halfA_pigeonhole_condition_and_nonlow_lock :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {c : ℂ} {η : ℝ},
      c ∈ Periods.hidden → Renorm.InfiniteReturns c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
      (∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M < ‖dyn c n‖) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∃ᶠ n : ℕ in atTop, Visits.Low c C n ∧ ‖dyn c n‖ ≤ C) ∧
      ∀ (N : ℕ) {δ C : ℝ}, 0 < δ → 0 < C →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (min (Metric.infDist c Mᶜ / 16) (η / (4 * C))) ∧
          ∃ J : Finset ℕ, C₀ * η < (J.card : ℝ) ∧
            (∀ m ∈ J, N ≤ m ∧ C < ‖dyn c m‖ ∧ ¬Visits.Low c C m) ∧
            ∃ i ∈ J,
              Pushforward.condition c i < ((J.card : ℝ) * ((i : ℝ) + 1)) / (C₀ * η * ρ) ∧
              Pushforward.condition c (i + 1) < ((J.card : ℝ) * ((i : ℝ) + 2)) / (C₀ * η) ∧
              (C₀ * η) / (32 * (J.card : ℝ) * ((i : ℝ) + 2)) ≤ ‖critical (i + 1) c‖ := by
  obtain ⟨C₀, hC₀, hsan⟩ := hidden_halfA_annular_pigeonhole_cubic_pinch_sandwich
  refine ⟨C₀, hC₀, fun {c η} hh hinf hη hlower => ?_⟩
  have hret : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖critical n c‖ < ε :=
    fun ε hε => infiniteReturns_frequently_small_critical hinf hε
  obtain ⟨hunb, hlow_freq⟩ := halfA_dyn_unbounded_of_small_returns hinf hη hlower hret
  refine ⟨hunb, hlow_freq, fun N {δ C} hδ hC => ?_⟩
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  set R₀ := Metric.infDist c Mᶜ
  have hR₀ : 0 < R₀ := hmax.1
  set δ' : ℝ := min δ (min (R₀ / 16) (η / (4 * C)))
  have hδ' : 0 < δ' := lt_min hδ (lt_min (by positivity) (by positivity))
  obtain ⟨ρ, hρ, hρle, J, hcard, hall, i, hiJ, _hd1_lb, hd1_lt, _hdi_lb, hdi_lt, _hS_gt⟩ :=
    hsan hh hinf hη hlower N hδ'
  have hρle' : ρ ≤ δ' := hρle.trans (min_le_left _ _)
  have hcard_pos : (0 : ℝ) < (J.card : ℝ) := lt_trans (mul_pos hC₀ hη) hcard
  have hnonlow : ∀ m ∈ J, N ≤ m ∧ C < ‖dyn c m‖ ∧ ¬Visits.Low c C m := by
    intro m hm
    have hm_props := hall m hm
    have hcm_lt : ‖critical m c‖ < η / (2 * C) := by
      have hρC : ρ ≤ η / (4 * C) := (hρle'.trans (min_le_right _ _)).trans (min_le_right _ _)
      have hlt : η / (4 * C) < η / (2 * C) := by
        apply div_lt_div_of_pos_left hη (by positivity)
        linarith
      exact lt_of_le_of_lt hm_props.2.2.2.1 (lt_of_le_of_lt hρC hlt)
    exact ⟨hm_props.1, halfA_not_low_of_small_critical hC hlower hcm_lt⟩
  have hcond_i : Pushforward.condition c i < ((J.card : ℝ) * ((i : ℝ) + 1)) / (C₀ * η * ρ) := by
    have h1 := (halfA_all_scales_condition_and_critical_lower hinf hη hlower i).1
    have h2 : ‖dyn c i‖ * ((i : ℝ) + 1) / η <
        ((J.card : ℝ) / (C₀ * ρ)) * ((i : ℝ) + 1) / η := by
      apply div_lt_div_of_pos_right _ hη
      exact mul_lt_mul_of_pos_right hdi_lt (by positivity)
    have hEq : ((J.card : ℝ) / (C₀ * ρ)) * ((i : ℝ) + 1) / η =
        ((J.card : ℝ) * ((i : ℝ) + 1)) / (C₀ * η * ρ) := by
      field_simp [hC₀.ne', hη.ne', hρ.ne']
    linarith
  have hcond_i1 : Pushforward.condition c (i + 1) <
      ((J.card : ℝ) * ((i : ℝ) + 2)) / (C₀ * η) := by
    have h1 := (halfA_all_scales_condition_and_critical_lower hinf hη hlower (i + 1)).1
    have hcast : (((i + 1 : ℕ) : ℝ) + 1) = (i : ℝ) + 2 := by push_cast; ring
    rw [hcast] at h1
    have h2 : ‖dyn c (i + 1)‖ * ((i : ℝ) + 2) / η <
        ((J.card : ℝ) / C₀) * ((i : ℝ) + 2) / η := by
      apply div_lt_div_of_pos_right _ hη
      exact mul_lt_mul_of_pos_right hd1_lt (by positivity)
    have hEq : ((J.card : ℝ) / C₀) * ((i : ℝ) + 2) / η =
        ((J.card : ℝ) * ((i : ℝ) + 2)) / (C₀ * η) := by
      field_simp [hC₀.ne', hη.ne']
    linarith
  have hcrit_i1 : (C₀ * η) / (32 * (J.card : ℝ) * ((i : ℝ) + 2)) ≤ ‖critical (i + 1) c‖ := by
    have hL : 0 < (J.card : ℝ) / C₀ := div_pos hcard_pos hC₀
    have h1 := (halfA_all_scales_condition_and_critical_lower hinf hη hlower (i + 1)).2
      ((J.card : ℝ) / C₀) hL hd1_lt.le
    have hcast : (((i + 1 : ℕ) : ℝ) + 1) = (i : ℝ) + 2 := by push_cast; ring
    rw [hcast] at h1
    have hEq : η / (32 * ((J.card : ℝ) / C₀) * ((i : ℝ) + 2)) =
        (C₀ * η) / (32 * (J.card : ℝ) * ((i : ℝ) + 2)) := by
      field_simp [hC₀.ne', hcard_pos.ne', show ((i : ℝ) + 2) ≠ 0 by positivity]
    linarith
  exact ⟨ρ, hρ, hρle', J, hcard, hnonlow, i, hiJ, hcond_i, hcond_i1, hcrit_i1⟩

/-- **Original Theorem 3 (Cells 4 & 5 — Half-B Cancelled Rational-Pinch Obstruction,
Maximal-Disk Center Exclusion on `Sublevel.piece`, and Positive `Cluster.mass` on `Periods.hidden`):** -/
public theorem hidden_halfB_rational_pinch_cancelled_and_sublevel_escape_lock
    {c : ℂ} (hh : c ∈ Periods.hidden) (hinf : Renorm.InfiniteReturns c)
    (hB : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    (∀ᶠ i : ℕ in atTop,
      1 / 28 < ‖dyn c (i + 1)‖ → ‖dyn c (i + 1)‖ < 27 / 64 →
        (deriv (critical i) c = 0 ∧
          ∀ n : ℕ, i = n + 1 → Metric.infDist c Mᶜ / 8 < ‖critical n c‖) ∨
        (0 < i ∧ ∃ k < i, ‖dyn c i‖ * ‖critical k c‖ ≤ 2 * (i : ℝ) * ‖critical i c‖ * ‖dyn c k‖) ∨
        (0 < i ∧ ∃ k < i,
          ‖dyn c k‖ * ‖deriv (critical i) c‖ ^ 2 ≤
            (216 / (Metric.infDist c Mᶜ) ^ 2) * (i : ℝ))) ∧
    (∀ {C A : ℝ}, 1 ≤ C → 0 < A →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
        ∃ x ∈ Sublevel.piece c (n + 1) (32 * A), ∃ i < n,
          ‖dyn x (n + 1)‖ < 32 * A ∧
          (∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖) ∧
          ‖dyn x (i + 1)‖ ≤ 16000 * (64 * A + 1) ∧
          ((dyn x (n + 1) = 0 ∧ Metric.infDist c Mᶜ ≤ dist c x) ∨
            (0 < ‖dyn x n‖ ∧
              ∀ j < n, 2000 * (64 * A + 1) * ‖critical n x‖ < 32 * A * ‖critical j x‖))) ∧
    (∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
        0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B) ∧
        (Surgery.Barrier.roots c (n + 1) B).Nonempty) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  set R₀ := Metric.infDist c Mᶜ
  have hR₀ : 0 < R₀ := hmax.1
  have hna : ¬Ample c := (hidden_pointwise_not_ample_and_zero_attracting_density hh).1
  have hsq := hidden_zero_free_deriv_squeeze_and_succ_transversality hh
  -- Part 1: cancelled rational-pinch obstruction
  have hpinch : ∀ᶠ i : ℕ in atTop,
      1 / 28 < ‖dyn c (i + 1)‖ → ‖dyn c (i + 1)‖ < 27 / 64 →
        (deriv (critical i) c = 0 ∧ ∀ n : ℕ, i = n + 1 → R₀ / 8 < ‖critical n c‖) ∨
        (0 < i ∧ ∃ k < i, ‖dyn c i‖ * ‖critical k c‖ ≤ 2 * (i : ℝ) * ‖critical i c‖ * ‖dyn c k‖) ∨
        (0 < i ∧ ∃ k < i, ‖dyn c k‖ * ‖deriv (critical i) c‖ ^ 2 ≤ (216 / R₀ ^ 2) * (i : ℝ)) := by
    filter_upwards [not_ample_eventually_rational_pinch_elementary_obstruction hinf hna]
      with i hobs hlo hhi
    rcases hobs hlo hhi with h0 | h1 | ⟨hipos, k, hk, hder⟩
    · left
      refine ⟨h0, fun n hn => ?_⟩
      by_contra hle
      push Not at hle
      have hge := (hsq.2.2.1 n hle).1
      rw [← hn, h0, norm_zero] at hge
      linarith
    · exact Or.inr (Or.inl h1)
    · right; right
      refine ⟨hipos, k, hk, ?_⟩
      have hck_pos : 0 < ‖critical k c‖ := norm_pos_iff.mpr (hinf.no_center k)
      have hstep_k : ‖dyn c (k + 1)‖ = 2 * ‖critical k c‖ * ‖dyn c k‖ := by
        rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
      have hsq_k : ‖deriv (critical k) c‖ ^ 2 ≤ (128 / R₀ ^ 2) * ‖critical k c‖ := hsq.1 k
      have h1 : (2 * ‖dyn c k‖ * ‖deriv (critical i) c‖ ^ 2) * ‖critical k c‖ ≤
          ((432 / R₀ ^ 2) * (i : ℝ)) * ‖critical k c‖ := by
        have hL : (2 * ‖dyn c k‖ * ‖deriv (critical i) c‖ ^ 2) * ‖critical k c‖ =
            ‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2 := by rw [hstep_k]; ring
        have hR : (27 / 8 : ℝ) * (i : ℝ) * ((128 / R₀ ^ 2) * ‖critical k c‖) =
            ((432 / R₀ ^ 2) * (i : ℝ)) * ‖critical k c‖ := by ring
        have hbound : (27 / 8 : ℝ) * (i : ℝ) * ‖deriv (critical k) c‖ ^ 2 ≤
            (27 / 8 : ℝ) * (i : ℝ) * ((128 / R₀ ^ 2) * ‖critical k c‖) :=
          mul_le_mul_of_nonneg_left hsq_k (by positivity)
        linarith
      have hcancel := le_of_mul_le_mul_right h1 hck_pos
      have halg : 2 * ((216 / R₀ ^ 2) * (i : ℝ)) = (432 / R₀ ^ 2) * (i : ℝ) := by ring
      linarith
  -- Part 2: sublevel encounter center exclusion from ball c R₀
  have hsublevel : ∀ {C A : ℝ}, 1 ≤ C → 0 < A →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
        ∃ x ∈ Sublevel.piece c (n + 1) (32 * A), ∃ i < n,
          ‖dyn x (n + 1)‖ < 32 * A ∧
          (∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖) ∧
          ‖dyn x (i + 1)‖ ≤ 16000 * (64 * A + 1) ∧
          ((dyn x (n + 1) = 0 ∧ R₀ ≤ dist c x) ∨
            (0 < ‖dyn x n‖ ∧
              ∀ j < n, 2000 * (64 * A + 1) * ‖critical n x‖ < 32 * A * ‖critical j x‖)) := by
    intro C A hC hA
    filter_upwards [low_sublevel_center_or_deep_record_of_inf_dyn_zero_of_not_ample hna hB hC hA]
      with n hfn hlow
    obtain ⟨x, hx, i, hi, hdx, hmin, hdi, hcase⟩ := hfn hlow
    refine ⟨x, hx, i, hi, hdx, hmin, hdi, ?_⟩
    rcases hcase with hzero | hrec
    · left
      refine ⟨hzero, ?_⟩
      by_contra hlt
      push Not at hlt
      have hx_ball : x ∈ ball c R₀ := by simpa [Metric.mem_ball, dist_comm] using hlt
      have hne_all : ∀ m : ℕ, dyn x m ≠ 0 := by
        intro m
        induction m with
        | zero => change (1 : ℂ) ≠ 0; norm_num
        | succ m ihm =>
            rw [dyn_succ]
            exact mul_ne_zero (mul_ne_zero (by norm_num) (hmax.2.2.1 x hx_ball m).1) ihm
      exact hne_all (n + 1) hzero
    · exact Or.inr hrec
  -- Part 3: positive Cluster.mass and nonempty Barrier.roots
  have hmass : ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
        0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B) ∧
        (Surgery.Barrier.roots c (n + 1) B).Nonempty := by
    intro C B hC hB1
    filter_upwards [low_barrier_roots_mass_pos_of_inf_dyn_zero_of_not_ample
        hinf.exceptional_mem.2 hna hC hB1 hB,
      low_barrier_roots_nonempty_of_inf_dyn_zero_of_not_ample
        hinf.exceptional_mem.2 hna hC hB1 hB] with n hpos hne hlow
    exact ⟨hpos hlow, hne hlow⟩
  exact ⟨hpinch, hsublevel, hmass⟩

/-- **Original Theorem 4 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):**
Upgrades Pass 144's exact 5-cell equivalence by equipping Cells 4 & 5 with the unconditional
deep-return `¬Return.Pass` cancelled dichotomy and Half-B `0 < Cluster.mass` lock. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_cancelled_pinch_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
          Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
          (∀ᶠ k in atTop, 16 * (r k * jac (U k)) ^ 2 ≤ score c (U k)) ∧
          Tendsto (fun k => score c (U k)) atTop atTop) ∧
        ((∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
          ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
            let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
            (∀ n, 1 ≤ m n) ∧
            (∀ n (i : Fin (m n)),
              r n / 4 < dist c (central (V n i.castSucc)).val ∧
              dist c (central (V n i.castSucc)).val < 3 * r n ∧
              1 / (12 * r n) ≤ jac (V n i.castSucc)) ∧
            (∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc)))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_dyn_prefix_pigeonhole_cells]
  have hnew : ∀ {c : ℂ}, Renorm.InfiniteReturns c → c ∈ Periods.hidden →
      (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
        ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
          ¬Return.Pass c (n + 1) ∧
          ((∃ k < n + 1,
            ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
              2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
          (∃ k < n + 1,
            ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
            ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
      ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
        ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
          0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)) := by
    intro c hinf hh
    refine ⟨fun {K} hK => ?_, fun hB {C B} hC hB1 => ?_⟩
    · filter_upwards [hidden_not_return_pass_deep_return_cancelled_dichotomy hh hinf hK]
        with n hn hdeep hdynK
      obtain ⟨_, hnp, _, hdich⟩ := hn hdeep hdynK
      exact ⟨hnp, hdich⟩
    · filter_upwards [(hidden_halfB_rational_pinch_cancelled_and_sublevel_escape_lock hh hinf hB).2.2 hC hB1]
        with n hn hlow
      exact (hn hlow).1
  have hcell4_eq :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
      obtain ⟨hd, hm⟩ := hnew hinf hh
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hd, hm⟩
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, _, _⟩
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  have hcell5_eq :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) ∧
        (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop,
          ‖critical n c‖ < Metric.infDist c Mᶜ / 16 → ‖dyn c (n + 1)‖ ≤ K →
            ¬Return.Pass c (n + 1) ∧
            ((∃ k < n + 1,
              ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤
                2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
            (∃ k < n + 1,
              ‖dyn c (k + 1)‖ < (128 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ∧
              ‖dyn c k‖ < (2048 / (Metric.infDist c Mᶜ) ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖))) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B))} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
      obtain ⟨hd, hm⟩ := hnew hinf hh
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hd, hm⟩
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, _, _⟩
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  rw [hcell4_eq, hcell5_eq]

end
