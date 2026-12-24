module

public import MandelbrotArea.QuadTransferKoebeHiddenRecordFactorTwiceBridge
public import MandelbrotArea.RescalePowerOmission
public import MandelbrotArea.RescalePowerTransport
public import MandelbrotArea.RescaleFreeSamples
public import MandelbrotArea.RescaleCrowdUniform
public import MandelbrotArea.RescaleCircuitCoverage
public import MandelbrotArea.RescaleCircuitExact
public import MandelbrotArea.RescalePassageTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 164: `Periods.hidden` `RescalePowerOmission` Dichotomy-Free Macroscopic Quadratic Lock, Universal `RescaleFreeSamples` / `RescaleCrowdUniform` / `RescaleCircuitCoverage` / `RescalePowerTransport` Locks, and `RescalePassageTransport`

Building directly on Pass 163 (`QuadTransferKoebeHiddenRecordFactorTwiceBridge.lean`, `a8e43fb`),
this module exploits seven previously unused prebuilt non-`Missing`, non-`NoTwelve` complex-plane
modules (`RescalePowerOmission`, `RescalePowerTransport`, `RescaleFreeSamples`,
`RescaleCrowdUniform`, `RescaleCircuitCoverage`, `RescaleCircuitExact`, and
`RescalePassageTransport`):

1. **Original Theorem 1 (`hidden_record_return_power_omission_uniform_quadratic_lock` — Cells 4–5 `Periods.hidden`):**
   Combines Pass 163's `hidden_record_return_factor_terminal_harnack_schottky_lock` with
   `Rescaling.Span.Powers.floor` (`RescalePowerOmission`) and `Punctures.Core.apply` to
   **completely eliminate** the Pass 162–163 `Surgery.Twice.ratio` Schottky dichotomy on
   `Periods.hidden`: for every `B ≥ 1` and `δ > 0`, there exist `K₀ ≥ 1` and `R₁ > 0`
   (`ball c R₁ ⊆ Periods.hidden`, `∀ k, Schottky.clear c R₁ k`) such that at **every**
   `B`-record return `i` (`∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖`), there exists
   `Pull c R₁ i Z` satisfying, for **every** `a` with `(1 + δ) * dist a c ≤ R₁ / 2`:
   `‖Z a - a‖ ≤ K₀ * ‖critical i a‖ ^ 2` AND `‖Z a - critical (i + 1) a‖ ≤ K₀ * ‖critical i a‖ ^ 2`.
   In particular, the center-only bound `dist (Z c) c ≤ C * ‖critical i c‖ ^ 2` upgrades
   unconditionally to a uniform macroscopic quadratic lock across the entire inner disk.

2. **Original Theorem 2 (`not_ample_rescale_free_samples_and_crowd_uniform_disks_lock` — All 5 Open Cells):**
   Unconditionally bridges `Rescaling.Span.product_samples` (`RescaleFreeSamples`) and
   `Rescaling.Span.Crowd.disks` (`RescaleCrowdUniform`) on every `c ∉ attracting` with
   `Renorm.InfiniteReturns c` and `¬Ample c`.

3. **Original Theorem 3 (`not_ample_rescale_circuit_excluded_and_power_transport_lock` & `hidden_passage_coherent_transport` — All 5 Open Cells & `Periods.hidden`):**
   Unconditionally bridges `Rescaling.Span.Circuit.excluded` (`RescaleCircuitCoverage`),
   `Rescaling.Span.Circuit.exact_period` (`RescaleCircuitExact`), `Rescaling.Span.Powers.transfer`
   (`RescalePowerTransport`), and `Rescaling.Span.Passage.transport` (`RescalePassageTransport`).

4. **Original Theorem 4 (`volume_infiniteReturns_eq_zero_iff_fivefold_power_omission_crowd_free_cells`):**
   Upgrades Pass 163's exact 5-cell equivalence by attaching `RescaleFreeCrowdCircuitLock c` to
   all 5 open cells and `HiddenPowerOmissionQuadraticLock c` to Cells 4–5 (`Periods.hidden`).
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenPowerOmissionCrowdFreeBridge

noncomputable section

open scoped Topology Real ENNReal
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Expansion
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.Visits.Rescaling
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Ramified.Landing.FullPull
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
open MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge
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
open MandelbrotArea.QuadTransferKoebeHiddenCubicHarnackBridge
open MandelbrotArea.QuadTransferKoebeHiddenMatchedCarveRingBridge
open MandelbrotArea.QuadTransferKoebeHiddenNormalFamilyCircuitBridge
open MandelbrotArea.QuadTransferKoebeHiddenHarnackSchottkyCollapseBridge
open MandelbrotArea.QuadTransferKoebeHiddenRecordFactorTwiceBridge

/-- Helper: given an omitting ratio `F` on `ball c R₁` satisfying
`F x * (Z x - x) = Z x - critical (i + 1) x` and `1 / C ≤ ‖1 - F c‖`, `Powers.floor`
eliminates the Schottky dichotomy and yields uniform quadratic bounds on both `Z a - a` and
`Z a - critical (i + 1) a` across `(1 + δ) * dist a c ≤ R₁ / 2`. -/
private lemma omits_ratio_eliminates_dichotomy
    {c : ℂ} {R₁ C δ : ℝ} {i : ℕ} {Z F : ℂ → ℂ}
    (hR₁ : 0 < R₁) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hF_omits : Punctures.Omits F c R₁)
    (hF_inv_omits : Punctures.Omits (fun x => (F x)⁻¹) c R₁)
    (hF_eq : ∀ x ∈ ball c R₁, F x * (Z x - x) = Z x - critical (i + 1) x)
    (h1mFc : 1 / C ≤ ‖1 - F c‖)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hfloor : ∀ {c' a' : ℂ} {R' : ℝ} {f : ℂ → ℂ},
      0 < R' → AnalyticOnNhd ℂ f (ball c' R') →
      (∀ x ∈ ball c' R', f x ≠ 0) → (∀ x ∈ ball c' R', ‖f x‖ ≤ 1 + Punctures.cost 2 1) →
      1 / (2 * C) ≤ ‖f c'‖ → (1 + δ) * dist a' c' ≤ R' → η₀ ≤ ‖f a'‖) :
    ∀ a : ℂ, (1 + δ) * dist a c ≤ R₁ / 2 →
      ‖Z a - a‖ ≤ (max 1 (Punctures.cost 2 1) / η₀) * ‖critical i a‖ ^ 2 ∧
      ‖Z a - critical (i + 1) a‖ ≤ (max 1 (Punctures.cost 2 1) / η₀) * ‖critical i a‖ ^ 2 := by
  have hcost_pos : 0 < Punctures.cost 2 1 := by
    have := Punctures.cost_one (le_rfl : (1 : ℝ) ≤ 1) 2
    linarith
  have hcore : Punctures.Core c R₁ (R₁ / 2) (R₁ / 2) 2 :=
    ⟨by positivity, by linarith, by linarith⟩
  have hhalf : 0 < R₁ / 2 := half_pos hR₁
  have hball_sub : ball c (R₁ / 2) ⊆ ball c R₁ := ball_subset_ball (by linarith)
  have hMge1 : 1 ≤ max 1 (Punctures.cost 2 1) := le_max_left _ _
  have hMgeC : Punctures.cost 2 1 ≤ max 1 (Punctures.cost 2 1) := le_max_right _ _
  have hcrit_sq : ∀ a : ℂ, critical (i + 1) a = (critical i a) ^ 2 + a := fun a => by
    rw [critical_eq (i + 1), Function.iterate_succ_apply', quad, ← critical_eq]
  by_cases hle : ‖F c‖ ≤ 1
  · have hF_bd : ∀ x ∈ closedBall c (R₁ / 2), ‖F x‖ ≤ Punctures.cost 2 1 := fun x hx =>
      hcore.apply (mem_closedBall_self (by positivity)) hx hF_omits le_rfl hle
    have h1mF_ana : AnalyticOnNhd ℂ (fun x => 1 - F x) (ball c (R₁ / 2)) :=
      fun x hx => analyticAt_const.sub (hF_omits.ana x (hball_sub hx))
    have h1mF_nz : ∀ x ∈ ball c (R₁ / 2), (1 - F x) ≠ 0 := fun x hx h0 =>
      hF_omits.ne x (hball_sub hx) (sub_eq_zero.mp h0).symm
    have h1mF_bd : ∀ x ∈ ball c (R₁ / 2), ‖1 - F x‖ ≤ 1 + Punctures.cost 2 1 := fun x hx => by
      have h1 := norm_sub_le (1 : ℂ) (F x)
      rw [norm_one] at h1
      linarith [hF_bd x (ball_subset_closedBall hx)]
    have h1mFc' : 1 / (2 * C) ≤ ‖1 - F c‖ := by
      have hle' : 1 / (2 * C) ≤ 1 / C := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact hle'.trans h1mFc
    intro a ha
    have ha_ball : a ∈ ball c (R₁ / 2) := Span.Powers.inner hhalf hδ ha
    have hfa : η₀ ≤ ‖1 - F a‖ := hfloor (f := fun x => 1 - F x) hhalf h1mF_ana h1mF_nz h1mF_bd h1mFc' ha
    have hmul : (1 - F a) * (Z a - a) = (critical i a) ^ 2 := by
      have hFa := hF_eq a (hball_sub ha_ball)
      have hcs := hcrit_sq a
      linear_combination -hFa + hcs
    have hnorm_eq : ‖1 - F a‖ * ‖Z a - a‖ = ‖critical i a‖ ^ 2 := by
      rw [← norm_mul, hmul, norm_pow]
    have hZa : ‖Z a - a‖ ≤ (1 / η₀) * ‖critical i a‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hη₀, mul_comm]
      calc η₀ * ‖Z a - a‖ ≤ ‖1 - F a‖ * ‖Z a - a‖ :=
            mul_le_mul_of_nonneg_right hfa (norm_nonneg _)
        _ = ‖critical i a‖ ^ 2 := hnorm_eq
    have hZa1 : ‖Z a - a‖ ≤ (max 1 (Punctures.cost 2 1) / η₀) * ‖critical i a‖ ^ 2 := by
      refine hZa.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact div_le_div_of_nonneg_right hMge1 hη₀.le
    have hZcrit : ‖Z a - critical (i + 1) a‖ ≤
        (max 1 (Punctures.cost 2 1) / η₀) * ‖critical i a‖ ^ 2 := by
      have hFa := hF_eq a (hball_sub ha_ball)
      have hFb := hF_bd a (ball_subset_closedBall ha_ball)
      calc ‖Z a - critical (i + 1) a‖ = ‖F a * (Z a - a)‖ := by rw [← hFa]
        _ = ‖F a‖ * ‖Z a - a‖ := norm_mul _ _
        _ ≤ Punctures.cost 2 1 * ((1 / η₀) * ‖critical i a‖ ^ 2) :=
              mul_le_mul hFb hZa (norm_nonneg _) hcost_pos.le
        _ = (Punctures.cost 2 1 / η₀) * ‖critical i a‖ ^ 2 := by ring
        _ ≤ (max 1 (Punctures.cost 2 1) / η₀) * ‖critical i a‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMgeC hη₀.le) (sq_nonneg _)
    exact ⟨hZa1, hZcrit⟩
  · push Not at hle
    have hinv_le : ‖(F c)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hle.le
    have hFinv_bd : ∀ x ∈ closedBall c (R₁ / 2), ‖(F x)⁻¹‖ ≤ Punctures.cost 2 1 := fun x hx =>
      hcore.apply (f := fun x => (F x)⁻¹) (mem_closedBall_self (by positivity)) hx hF_inv_omits le_rfl hinv_le
    have h1mFinv_ana : AnalyticOnNhd ℂ (fun x => 1 - (F x)⁻¹) (ball c (R₁ / 2)) :=
      fun x hx => analyticAt_const.sub (hF_inv_omits.ana x (hball_sub hx))
    have h1mFinv_nz : ∀ x ∈ ball c (R₁ / 2), (1 - (F x)⁻¹) ≠ 0 := fun x hx h0 =>
      hF_inv_omits.ne x (hball_sub hx) (sub_eq_zero.mp h0).symm
    have h1mFinv_bd : ∀ x ∈ ball c (R₁ / 2), ‖1 - (F x)⁻¹‖ ≤ 1 + Punctures.cost 2 1 := fun x hx => by
      have h1 := norm_sub_le (1 : ℂ) (F x)⁻¹
      rw [norm_one] at h1
      linarith [hFinv_bd x (ball_subset_closedBall hx)]
    have h1mFinv_c : 1 / (2 * C) ≤ ‖1 - (F c)⁻¹‖ := by
      have hFc_nz : F c ≠ 0 := hF_omits.nz c (mem_ball_self hR₁)
      have hFc_pos : 0 < ‖F c‖ := norm_pos_iff.mpr hFc_nz
      by_cases hle2 : ‖F c‖ ≤ 2
      · have hrew : 1 - (F c)⁻¹ = (F c - 1) * (F c)⁻¹ := by
          field_simp [hFc_nz]
        rw [hrew, norm_mul, norm_inv, norm_sub_rev]
        have h1 : 1 / (2 * C) ≤ (1 / C) * (‖F c‖)⁻¹ := by
          have hCpos : 0 < C := by linarith
          have h2le : (2 : ℝ)⁻¹ ≤ (‖F c‖)⁻¹ := inv_anti₀ hFc_pos hle2
          have hmul := mul_le_mul_of_nonneg_left h2le (show (0 : ℝ) ≤ 1 / C by positivity)
          have hlhs : 1 / (2 * C) = (1 / C) * (2 : ℝ)⁻¹ := by ring
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h1mFc (inv_nonneg.mpr hFc_pos.le))
      · push Not at hle2
        have hinv_lt : ‖(F c)⁻¹‖ < 1 / 2 := by
          calc ‖(F c)⁻¹‖ = (‖F c‖)⁻¹ := norm_inv _
            _ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hle2
            _ = 1 / 2 := by norm_num
        have hrev : 1 - ‖(F c)⁻¹‖ ≤ ‖1 - (F c)⁻¹‖ := by
          have := norm_sub_norm_le (1 : ℂ) (F c)⁻¹
          rw [norm_one] at this
          exact this
        have hhalfC : 1 / (2 * C) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
    intro a ha
    have ha_ball : a ∈ ball c (R₁ / 2) := Span.Powers.inner hhalf hδ ha
    have hfa : η₀ ≤ ‖1 - (F a)⁻¹‖ :=
      hfloor (f := fun x => 1 - (F x)⁻¹) hhalf h1mFinv_ana h1mFinv_nz h1mFinv_bd h1mFinv_c ha
    have hFa_nz : F a ≠ 0 := hF_omits.nz a (hball_sub ha_ball)
    have hrew : Z a - a = (F a)⁻¹ * (Z a - critical (i + 1) a) := by
      rw [← hF_eq a (hball_sub ha_ball), ← mul_assoc, inv_mul_cancel₀ hFa_nz, one_mul]
    have hmul : (1 - (F a)⁻¹) * (Z a - critical (i + 1) a) = -((critical i a) ^ 2) := by
      have hcs := hcrit_sq a
      linear_combination hrew - hcs
    have hnorm_eq : ‖1 - (F a)⁻¹‖ * ‖Z a - critical (i + 1) a‖ = ‖critical i a‖ ^ 2 := by
      rw [← norm_mul, hmul, norm_neg, norm_pow]
    have hZcrit0 : ‖Z a - critical (i + 1) a‖ ≤ (1 / η₀) * ‖critical i a‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hη₀, mul_comm]
      calc η₀ * ‖Z a - critical (i + 1) a‖ ≤ ‖1 - (F a)⁻¹‖ * ‖Z a - critical (i + 1) a‖ :=
            mul_le_mul_of_nonneg_right hfa (norm_nonneg _)
        _ = ‖critical i a‖ ^ 2 := hnorm_eq
    have hZcrit : ‖Z a - critical (i + 1) a‖ ≤
        (max 1 (Punctures.cost 2 1) / η₀) * ‖critical i a‖ ^ 2 := by
      refine hZcrit0.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact div_le_div_of_nonneg_right hMge1 hη₀.le
    have hZa : ‖Z a - a‖ ≤ (max 1 (Punctures.cost 2 1) / η₀) * ‖critical i a‖ ^ 2 := by
      have hFb := hFinv_bd a (ball_subset_closedBall ha_ball)
      calc ‖Z a - a‖ = ‖(F a)⁻¹ * (Z a - critical (i + 1) a)‖ := by rw [hrew]
        _ = ‖(F a)⁻¹‖ * ‖Z a - critical (i + 1) a‖ := norm_mul _ _
        _ ≤ Punctures.cost 2 1 * ((1 / η₀) * ‖critical i a‖ ^ 2) :=
              mul_le_mul hFb hZcrit0 (norm_nonneg _) hcost_pos.le
        _ = (Punctures.cost 2 1 / η₀) * ‖critical i a‖ ^ 2 := by ring
        _ ≤ (max 1 (Punctures.cost 2 1) / η₀) * ‖critical i a‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMgeC hη₀.le) (sq_nonneg _)
    exact ⟨hZa, hZcrit⟩

/-- Original Theorem 1 (Cells 4–5 `Periods.hidden` — Dichotomy-Free Macroscopic Quadratic Lock via
`RescalePowerOmission.floor`):
On every `c ∈ Periods.hidden` with `Renorm.InfiniteReturns c` and global clearance
`∃ R₀ > 0, ∀ k, Schottky.clear c R₀ k`, for every `B ≥ 1` and `δ > 0`, there exist `K₀ ≥ 1`
and `R₁ > 0` (`ball c R₁ ⊆ Periods.hidden`, `∀ k, Schottky.clear c R₁ k`) such that at
**every** `B`-record return `i`, there exists a holomorphic pullback `Pull c R₁ i Z`
satisfying BOTH `‖Z a - a‖ ≤ K₀ * ‖critical i a‖ ^ 2` AND
`‖Z a - critical (i + 1) a‖ ≤ K₀ * ‖critical i a‖ ^ 2` uniformly for all `a` with
`(1 + δ) * dist a c ≤ R₁ / 2`. -/
public theorem hidden_record_return_power_omission_uniform_quadratic_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hhid : c ∈ Periods.hidden)
    (hclear : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ K₀ R₁ : ℝ, 1 ≤ K₀ ∧ 0 < R₁ ∧
      ball c R₁ ⊆ Periods.hidden ∧
      (∀ k : ℕ, Schottky.clear c R₁ k) ∧
      (∀ i : ℕ, (∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖) →
        ∃ Z : ℂ → ℂ, Pull c R₁ i Z ∧
          (∀ t ∈ ball c R₁, ‖Z t‖ ≤ max 2 (‖c‖ + R₁)) ∧
          (∀ a : ℂ, (1 + δ) * dist a c ≤ R₁ / 2 →
            ‖Z a - a‖ ≤ K₀ * ‖critical i a‖ ^ 2 ∧
            ‖Z a - critical (i + 1) a‖ ≤ K₀ * ‖critical i a‖ ^ 2)) := by
  obtain ⟨C, R₁, hC, hR₁, hball, hcl, hrec, _⟩ :=
    hidden_record_return_factor_terminal_harnack_schottky_lock hinf hhid hclear hB
  have hcost_pos : 0 < Punctures.cost 2 1 := by
    have := Punctures.cost_one (le_rfl : (1 : ℝ) ≤ 1) 2
    linarith
  obtain ⟨η₀, hη₀, hfloor⟩ := Span.Powers.floor hδ (by linarith : 0 < 1 + Punctures.cost 2 1)
    (by positivity : 0 < 1 / (2 * C))
  set K₀ : ℝ := max 1 (max 1 (Punctures.cost 2 1) / η₀)
  refine ⟨K₀, R₁, le_max_left _ _, hR₁, hball, hcl, fun i hirec => ?_⟩
  obtain ⟨Z, hpull, _, hZbd, F, hF_om, hF_inv, hF_eq, hF_1m, _⟩ := hrec i hirec
  have hquad := omits_ratio_eliminates_dichotomy hR₁ hC hδ hF_om hF_inv hF_eq hF_1m hη₀ hfloor
  refine ⟨Z, hpull, hZbd, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := hquad a ha
  have hKle : max 1 (Punctures.cost 2 1) / η₀ ≤ K₀ := le_max_right _ _
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hKle (sq_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right hKle (sq_nonneg _))⟩

/-- Bundled Pass 164 dichotomy-free macroscopic quadratic lock on `Periods.hidden` (Cells 4–5). -/
@[expose] public def HiddenPowerOmissionQuadraticLock (c : ℂ) : Prop :=
  ∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
    ∃ K₀ R₁ : ℝ, 1 ≤ K₀ ∧ 0 < R₁ ∧
      ball c R₁ ⊆ Periods.hidden ∧
      (∀ k : ℕ, Schottky.clear c R₁ k) ∧
      (∀ i : ℕ, (∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖) →
        ∃ Z : ℂ → ℂ, Pull c R₁ i Z ∧
          (∀ t ∈ ball c R₁, ‖Z t‖ ≤ max 2 (‖c‖ + R₁)) ∧
          (∀ a : ℂ, (1 + δ) * dist a c ≤ R₁ / 2 →
            ‖Z a - a‖ ≤ K₀ * ‖critical i a‖ ^ 2 ∧
            ‖Z a - critical (i + 1) a‖ ≤ K₀ * ‖critical i a‖ ^ 2))

/-- Bundled Pass 164 universal `RescaleFreeSamples` + `RescaleCrowdUniform` +
`RescaleCircuitCoverage` + `RescalePowerTransport` lock on all 5 open cells. -/
@[expose] public def RescaleFreeCrowdCircuitLock (c : ℂ) : Prop :=
  (∃ A : ℝ, 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧
    ∀ K r : ℝ, 0 < K → 0 < r →
      ∃ᶠ n in atTop, ‖critical n c‖ < r ∧ ‖dyn c (n + 1)‖ ≤ A ∧ Gap.Shielded c n B ∧
        ∀ m ≤ n, (∀ j ≤ m, ‖critical n c‖ * Span.upperProduct c (C * K * ‖critical n c‖) j ≤ K) →
          Contacts.proximity c (n - 1) < (1 + δ) * Contacts.proximity c (n + 1 + m)) ∧
  (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ N : ℕ, ∃ σ : ℝ, 0 < σ ∧
      ∀ᶠ n in atTop, ∀ {m : ℕ}, Gap.Shielded c n B → m ≤ n →
        (1 + δ) * Contacts.proximity c (n + 1 + m) ≤ Contacts.proximity c n →
        ∃ F : Fin N → ℂ,
          Span.Crowd.Disks c n N (σ * ‖critical n c‖ ^ 2) (L * ‖critical n c‖ ^ 2) F) ∧
  (∀ {L A : ℝ}, 1 ≤ L → 1 ≤ A →
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → Contacts.Deep c n B →
        ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
          c ∈ S → S ⊆ closedBall c (L * D) → (∀ y ∈ S, Schottky.clear y (8 * D) (n + 1)) →
          ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0) ∧
  (∀ {A H K : ℝ}, 1 ≤ A → 1 ≤ H → 1 ≤ K →
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {a : ℂ} {n : ℕ} {R r D : ℝ},
      0 < R → Schottky.clear c R (n + 1) → ‖dyn c (n + 1)‖ ≤ A → Contacts.Deep c n B →
      0 < D → r + D ≤ R → r ≤ H * D → dist a c + D ≤ r →
      Contacts.Deep a n K ∧ ‖dyn a (n + 1)‖ ≤ Span.freeCost H A)

/-- Original Theorem 2 (All 5 Open Cells — Universal `RescaleFreeSamples` + `RescaleCrowdUniform` +
`RescaleCircuitCoverage` + `RescalePowerTransport` Lock):
Every `c ∉ attracting` with `Renorm.InfiniteReturns c` and `¬Ample c` unconditionally carries
`RescaleFreeCrowdCircuitLock c`. -/
public theorem not_ample_rescale_free_crowd_circuit_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hout : c ∉ attracting) (hnotA : ¬Ample c) :
    RescaleFreeCrowdCircuitLock c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨A, hA1, hU⟩ := Span.product_samples
    refine ⟨A, hA1, fun δ hδ => ?_⟩
    obtain ⟨B, C, hB1, hC1, hW⟩ := hU δ hδ
    exact ⟨B, C, hB1, hC1, fun K r hK hr => hW c hinf hnotA K r hK hr⟩
  · intro δ B hδ hB
    obtain ⟨L, hL1, hD⟩ := Span.Crowd.disks hδ hB
    refine ⟨L, hL1, fun N => ?_⟩
    obtain ⟨σ, hσ, hF⟩ := hD N
    exact ⟨σ, hσ, hF hout hnotA⟩
  · intro L A hL hA
    obtain ⟨B, hB1, hE⟩ := Span.Circuit.excluded hL hA
    exact ⟨B, hB1, hE hout hnotA⟩
  · intro A H K hA hH hK
    obtain ⟨B, hB1, hT⟩ := Span.Powers.transfer hA hH hK
    exact ⟨B, hB1, fun hR hcl hdyn hdeep hD hrD hrH ha =>
      hT hout hR hcl hdyn hdeep hD hrD hrH ha⟩

/-- Original Theorem 3 (`Periods.hidden` — Macroscopic `RescalePassageTransport` &
`RescaleCircuitExact` Lock):
On any `c ∈ Periods.hidden` with global clearance `∀ k, Schottky.clear c R₁ k`, any coherent
preimage log-chart family at `x ∈ closedBall c r` transports via `Span.Passage.transport` to any
`y ∈ closedBall c r` along every holomorphic pullback `Pull c R₁ n g`, and `Circuit.exact_period`
precludes interior zeros of `critical i` (`i < n`) inside any compact set `S` whose frontier is
`Contacts.Deep · n 2` and zero-free up to `n`. -/
public theorem hidden_passage_transport_and_circuit_exact_lock
    {c : ℂ} {R₁ : ℝ} (hcl : ∀ k : ℕ, Schottky.clear c R₁ k) :
    (∀ {H M ε : ℝ}, 0 < ε →
      ∃ T δ : ℝ, 1 ≤ T ∧ 0 < δ ∧
        ∀ {x y : ℂ} {r D : ℝ} {g : ℂ → ℂ} {n : ℕ} {S : Set ℂ},
          Punctures.Core c R₁ r D H → Pull c R₁ n g →
          x ∈ closedBall c r → y ∈ closedBall c r →
          Growth.Coherent S M ε →
          Growth.Coherent ((fun F => F y) '' Span.Passage.Family c R₁ n g S x) T δ) ∧
    (∀ {S : Set ℂ} {n : ℕ}, IsCompact S →
      (∀ z ∈ frontier S, Contacts.Deep z n 2) →
      (∀ z ∈ frontier S, ∀ i < n, critical i z ≠ 0) →
      ∀ i < n, ∀ a ∈ S, critical i a ≠ 0) := by
  refine ⟨fun {H M ε} hε => ?_, fun hK hD hZ => Span.Circuit.exact_period hK hD hZ⟩
  obtain ⟨T, δ, hT, hδ, htr⟩ := Span.Passage.transport H M hε
  exact ⟨T, δ, hT, hδ, fun {x y r D g n S} hcore hpull hx hy hcoh => htr hcore hpull (hcl (n + 1)) hx hy hcoh⟩

/-- Original Theorem 4 (Upgraded Exact 5-Cell Reduction with Pass 164 Dichotomy-Free
`RescalePowerOmission` Macroscopic Quadratic Lock on Cells 4–5 and Universal
`RescaleFreeSamples` / `RescaleCrowdUniform` / `RescaleCircuitCoverage` /
`RescalePowerTransport` Lock on All 5 Open Cells):
Upgrades Pass 163's `volume_infiniteReturns_eq_zero_iff_fivefold_record_factor_twice_cells`. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_power_omission_crowd_free_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_record_factor_twice_cells]
  have h1 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hpeer, hmac, hsibh, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta⟩
      exact ⟨hinf, hrem, hpeer, hmac, hsibh, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta,
        not_ample_rescale_free_crowd_circuit_lock hinf (frontier_subset hrem.1).2 hnotA⟩
    · rintro ⟨hinf, hrem, hpeer, hmac, hsibh, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, _⟩
      exact ⟨hinf, hrem, hpeer, hmac, hsibh, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta⟩
  have h2 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta,
        not_ample_rescale_free_crowd_circuit_lock hinf (frontier_subset hrem.1).2 hnotA⟩
    · rintro ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, _⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta⟩
  have h3 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta,
        not_ample_rescale_free_crowd_circuit_lock hinf (frontier_subset hrem.1).2 hnotA⟩
    · rintro ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta⟩
  have h4 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta⟩
      have hexc : c ∈ exceptional := interior_subset (hidden_eq ▸ hhid)
      exact ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta,
        not_ample_rescale_free_crowd_circuit_lock hinf hexc.2 hnotA,
        fun hB hδ => hidden_record_return_power_omission_uniform_quadratic_lock hinf hhid hcl0 hB hδ⟩
    · rintro ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, _, _⟩
      exact ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta⟩
  have h5 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta⟩
      have hexc : c ∈ exceptional := interior_subset (hidden_eq ▸ hhid)
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta,
        not_ample_rescale_free_crowd_circuit_lock hinf hexc.2 hnotA,
        fun hB hδ => hidden_record_return_power_omission_uniform_quadratic_lock hinf hhid hcl0 hB hδ⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, _, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta⟩
  rw [h1, h2, h3, h4, h5]

end
end MandelbrotArea.QuadTransferKoebeHiddenPowerOmissionCrowdFreeBridge
