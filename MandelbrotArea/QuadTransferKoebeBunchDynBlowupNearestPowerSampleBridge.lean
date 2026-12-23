module

public import MandelbrotArea.QuadTransferKoebeTwiceMarginFloorPowerBarrierBridge
public import MandelbrotArea.EqualEstimate
public import MandelbrotArea.ContactBunch
public import MandelbrotArea.RescaleNearestMotion
public import MandelbrotArea.RescalePowerWindow
public import MandelbrotArea.RescalePowerDisk
public import MandelbrotArea.RescalePowerSampleDisk
public import MandelbrotArea.RescalePowerApprox
public import MandelbrotArea.RescalePowerBlock
public import MandelbrotArea.RescalePowerModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 166: Cell 1 `Contacts.Gap` + `Punctures.Bunch` + Unconditional `‖dyn c (period (U k))‖ → ∞` Blowup, Cells 4–5 Canonical `Span.Nearest` Quadratic Pinning + Fixed-Macroscopic-Disk `RescalePowerDisk`/`SampleDisk`/`Model` Lock, and Universal `PowerWindowDiskSampleApproxLock`

Building directly on Pass 165 (`QuadTransferKoebeTwiceMarginFloorPowerBarrierBridge.lean`, `a23f615`),
this module exploits nine previously unused prebuilt non-`Missing`, non-`NoTwelve` complex-plane
modules (`EqualEstimate`, `ContactBunch`, `RescaleNearestMotion`, `RescalePowerWindow`,
`RescalePowerDisk`, `RescalePowerSampleDisk`, `RescalePowerApprox`, `RescalePowerBlock`, and
`RescalePowerModel`):

1. **Original Theorem 1 (`strictInterior_gap_and_bunch` & `strictInteriorMacroscopicWindowPeer_bunch_and_dyn_blowup` — Cell 1):**
   Every active `StrictInteriorMacroscopicWindowPeer` scale `(U k, r k)` with margin `ε > 0`
   unconditionally carries both `Contacts.Gap c (U k) (min ε 1)` and
   `Punctures.Bunch c (U k) (min ε 1) 1` (witnessed by the singleton `{U k}`). Pairing this with
   `Punctures.equal_coverage` (`EqualEstimate`) strictly upgrades Pass 165's `¬Visits.Low` to an
   **unconditional blowup `A < ‖dyn c (period (U k))‖`** for **every `A > 0`**, eventually along
   all active strict-interior scales.

2. **Original Theorem 2 (`hidden_nearest_quadratic_pinning_and_macroscopic_power_sample_lock` — Cells 4–5 `Periods.hidden`):**
   - **Canonical nearest-zero pullback & uniform macroscopic quadratic pinning:** Combining
     `RescaleNearestMotion.nearest` / `moves` with Pass 164's dichotomy-free uniform quadratic lock
     (`RescalePowerOmission.floor`) proves that for every `B ≥ 1, δ > 0` there exist `K₁ > 0, R₁ > 0`
     with `ball c R₁ ⊆ Periods.hidden` and `∀ k, Schottky.clear c R₁ k` such that every level `n`
     carries a canonical nearest-zero pullback `Span.Nearest c R₁ n Y`, and at **every** `B`-record
     return `i` (`∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖`), **every** `Span.Nearest c R₁ i Y`
     satisfies `dist (Y a) a ≤ K₁ * ‖critical i a‖ ^ 2` uniformly on `(1 + δ) * dist a c ≤ R₁ / 2`.
   - **Fixed-macroscopic-disk `RescalePowerDisk` + `RescalePowerSampleDisk` + `RescalePowerModel` lock:**
     On any `R₀ > 0` with `∀ n, R₀ ≤ Contacts.proximity c n`, every `a ∈ ball c (R₀ / (1 + δ))`
     (independent of `n`) simultaneously carries `critical n a ≠ 0`, `Contacts.Deep a n Q`,
     `‖dyn a (n + 1)‖ ≤ L`, `‖Span.Powers.model n a‖ ≤ L`, and nonvanishing uniform approximation
     `Span.Powers.sample n j a ≠ 0`, `‖Span.Powers.sample n j a‖ ≤ T`,
     `‖Span.Powers.sample n j a - critical j (Span.Powers.model n a)‖ ≤ ε`, and
     `‖critical j (Span.Powers.model n a)‖ ≤ T + ε`.

3. **Original Theorem 3 (`not_ample_power_window_disk_sample_approx_lock` — All 5 Open Cells):**
   Unconditionally bridges `Span.Powers.multiples` (`RescalePowerWindow`), `Span.Powers.on_inner` /
   `disk` / `on_circle` (`RescalePowerDisk`), `Span.Powers.sampling` (`RescalePowerSampleDisk`),
   `Span.Powers.blocks` / `fixed_multiples` (`RescalePowerBlock`), `Span.Powers.sample_bound`
   (`RescalePowerModel`), and `Span.Powers.approximate` (`RescalePowerApprox`) across all 5 cells.

4. **Original Theorem 4 (`volume_infiniteReturns_eq_zero_iff_fivefold_bunch_dyn_blowup_nearest_power_sample_cells`):**
   Upgrades Pass 165's exact 5-cell equivalence with all three Pass 166 locks.
-/

namespace MandelbrotArea.QuadTransferKoebeBunchDynBlowupNearestPowerSampleBridge

open MeasureTheory Filter Set Metric
open scoped Topology
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Expansion
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.Visits.Rescaling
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
open MandelbrotArea.QuadTransferKoebeHiddenPowerOmissionCrowdFreeBridge
open MandelbrotArea.QuadTransferKoebeTwiceMarginFloorPowerBarrierBridge

private lemma window_separates_le_period_centers' {U W : ↑components} {R : ℝ}
    (hw : Punctures.Shape.Window U R) (hper : period W ≤ period U) (hne : W ≠ U) :
    8 * R ≤ dist (central W).val (central U).val := by
  by_contra hlt
  push Not at hlt
  have hW_in : (central W).val ∈ ball (central U).val (8 * R) := Metric.mem_ball.mpr hlt
  rcases lt_or_eq_of_le hper with hltp | heqp
  · have hcl0 : clear (central U).val (8 * R) (period U - 1 - 0) := by
      simpa [Nat.sub_zero] using hw.free
    have hge := Ramified.smaller_dist_offset hcl0 (by omega : period W + 0 < period U)
    exact (Metric.mem_ball.mp hW_in).not_ge hge
  · have hcritW : critical (period U - 1) (central W).val = 0 := by
      rw [← heqp]
      exact (central_hit W).hit
    have hEq := hw.only (central W).val hW_in hcritW
    have hsep := (distinct_components_center_separation hne).1
    rw [hEq, dist_self] at hsep
    have h1 : 0 < 1 / (4 * jac U) := div_pos one_pos (by linarith [jac_pos U])
    have h2 : 0 < 1 / (4 * jac W) := div_pos one_pos (by linarith [jac_pos W])
    linarith

/-- Lemma 1a (Cell 1): Any strict-interior macroscopic window `(H, R)` around `c ∉ attracting`
with margin `ε > 0` unconditionally carries both `Contacts.Gap c H (min ε 1)` and
`Punctures.Bunch c H (min ε 1) 1`. -/
public theorem strictInterior_gap_and_bunch
    {c : ℂ} {H : ↑components} {ε R : ℝ}
    (_hout : c ∉ attracting) (hε : 0 < ε) (hR : 0 < R)
    (hwin : Punctures.Shape.Window H R)
    (hdist : dist c (central H).val ≤ (4 / (1 + ε)) * R) :
    Contacts.Gap c H (min ε 1) ∧ Punctures.Bunch c H (min ε 1) 1 := by
  set δ : ℝ := min ε 1
  have hδle : δ ≤ ε := min_le_left _ _
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hscaled : (1 + δ) * dist c (central H).val ≤ 4 * R := by
    have h1 : (1 + δ) * dist c (central H).val ≤ (1 + ε) * ((4 / (1 + ε)) * R) :=
      mul_le_mul (by linarith) hdist dist_nonneg h1ε.le
    have h2 : (1 + ε) * ((4 / (1 + ε)) * R) = 4 * R := by
      field_simp [h1ε.ne']
    linarith
  have hdist_lt : dist c (central H).val < 4 * R := by
    have hlt : 4 / (1 + ε) < 4 := by
      rw [div_lt_iff₀ h1ε]
      linarith
    calc dist c (central H).val ≤ (4 / (1 + ε)) * R := hdist
      _ < 4 * R := mul_lt_mul_of_pos_right hlt hR
  have hcl_per : Schottky.clear c (dist c (central H).val) (period H) := by
    intro t ht j hj
    have ht8 : t ∈ ball (central H).val (8 * R) := by
      rw [Metric.mem_ball] at ht ⊢
      have htri := dist_triangle t c (central H).val
      linarith
    have hne : t ≠ (central H).val := by
      intro heq
      rw [heq, Metric.mem_ball, dist_comm] at ht
      exact lt_irrefl _ ht
    have hper_pos : 0 < period H := period_pos H
    by_cases hjlt : j < period H - 1
    · exact hwin.free t ht8 j hjlt
    · have hjeq : j = period H - 1 := by omega
      subst hjeq
      intro hcrit
      exact hne (hwin.only t ht8 hcrit)
  have hcl_prev : Schottky.clear c ((1 + δ) * dist c (central H).val) (period H - 1) := by
    intro t ht j hj
    have ht8 : t ∈ ball (central H).val (8 * R) := by
      rw [Metric.mem_ball] at ht ⊢
      have htri := dist_triangle t c (central H).val
      linarith
    exact hwin.free t ht8 j hj
  have hgap : Contacts.Gap c H δ := ⟨hcl_per, hcl_prev⟩
  have hsub : period H - 1 + 1 = period H := Nat.sub_add_cancel (period_pos H)
  have hbunch : Punctures.Bunch c H δ 1 := by
    refine ⟨{H}, Finset.mem_singleton_self H, ?_, ?_⟩
    · intro G hG
      rw [Finset.mem_singleton] at hG
      subst hG
      exact le_rfl
    · refine ⟨by simp, ?_, ?_⟩
      · intro G hG
        rw [Finset.mem_singleton] at hG
        subst hG
        exact hsub.symm
      · intro G hper hGdist
        rw [Finset.mem_singleton]
        by_contra hne
        have hper' : period G ≤ period H := by omega
        have hsep := window_separates_le_period_centers' hwin hper' hne
        have htri := dist_triangle (central G).val c (central H).val
        rw [dist_comm (central G).val c] at htri
        linarith
  exact ⟨hgap, hbunch⟩

/-- Bundled Pass 166 Cell 1 `Contacts.Gap` + `Punctures.Bunch` + unconditional
`‖dyn c (period (U k))‖ → ∞` blowup lock on `StrictInteriorMacroscopicWindowPeer`. -/
@[expose] public def StrictInteriorBunchDynBlowupLock (c : ℂ) : Prop :=
  ∃ (ε : ℝ), 0 < ε ∧
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k) ∧
      (∀ᶠ k in atTop,
        0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          Contacts.Gap c (U k) (min ε 1) ∧ Punctures.Bunch c (U k) (min ε 1) 1) ∧
      (∀ A : ℝ, 0 < A →
        ∀ᶠ k in atTop,
          0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            A < ‖dyn c (period (U k))‖)

/-- Original Theorem 1 (Cell 1 — Unconditional `Contacts.Gap`, `Punctures.Bunch`, and
`‖dyn c (period (U k))‖ → ∞` Blowup on `StrictInteriorMacroscopicWindowPeer`):
Strictly upgrades Pass 165's `¬Visits.Low c A (period (U k))` to genuine unbounded blowup
`A < ‖dyn c (period (U k))‖` for every `A > 0` via `Punctures.equal_coverage`. -/
public theorem strictInteriorMacroscopicWindowPeer_bunch_and_dyn_blowup
    {c : ℂ} (hout : c ∉ attracting) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    StrictInteriorBunchDynBlowupLock c := by
  obtain ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩ := hsi
  refine ⟨ε, hε, U, r, hwin, hr0, hper, hfreq, ?_, ?_⟩
  · filter_upwards [hwin] with k hwk hrk hdk
    exact strictInterior_gap_and_bunch hout hε hrk hwk hdk
  · intro A hA
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq_bad : ∃ᶠ k in atTop,
        Punctures.Shape.Window (U k) (r k) ∧
        0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
        ‖dyn c (period (U k))‖ ≤ A := by
      refine (hnot.and_eventually hwin).mono ?_
      intro k ⟨hbad, hwk⟩
      push Not at hbad
      exact ⟨hwk, hbad.1, hbad.2.1, hbad.2.2⟩
    have hδ0 : 0 < min ε 1 := lt_min hε one_pos
    apply hnotA
    refine Punctures.equal_coverage hout 1 hδ0 hA ?_
    rw [Filter.frequently_atTop]
    intro N
    have hperN : ∀ᶠ k in atTop, N ≤ period (U k) := hper.eventually_ge_atTop N
    obtain ⟨k, ⟨hwk, hrk, hdk, hdyn⟩, hge⟩ := (hfreq_bad.and_eventually hperN).exists
    have hbunch := (strictInterior_gap_and_bunch hout hε hrk hwk hdk).2
    exact ⟨period (U k), hge, U k, le_rfl, hbunch, hdyn⟩

/-- Original Theorem 2 (Cells 4–5 `Periods.hidden` — Canonical `Span.Nearest` Quadratic Pinning +
Fixed-Macroscopic-Disk `RescalePowerDisk` / `RescalePowerSampleDisk` / `RescalePowerModel` Lock):
Combines `RescaleNearestMotion.nearest` / `moves` with Pass 164's dichotomy-free quadratic lock
(`RescalePowerOmission.floor`) and bridges `RescalePowerDisk.on_inner`, `RescalePowerModel.model_size`,
and `RescalePowerSampleDisk.sampling` on a fixed macroscopic disk `ball c (R₀ / (1 + δ))`. -/
public theorem hidden_nearest_quadratic_pinning_and_macroscopic_power_sample_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hhid : c ∈ Periods.hidden)
    (hnotA : ¬Ample c)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hcl₀ : ∀ k : ℕ, Schottky.clear c R₀ k)
    (hprox₀ : ∀ n : ℕ, R₀ ≤ Contacts.proximity c n) :
    (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
      ∃ K₁ R₁ : ℝ, 0 < K₁ ∧ 0 < R₁ ∧
        ball c R₁ ⊆ Periods.hidden ∧
        (∀ k : ℕ, Schottky.clear c R₁ k) ∧
        (∀ n : ℕ, ∃ Y : ℂ → ℂ, Span.Nearest c R₁ n Y) ∧
        (∀ i : ℕ, (∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖) →
          ∀ {Y : ℂ → ℂ}, Span.Nearest c R₁ i Y →
          ∀ {a : ℂ}, (1 + δ) * dist a c ≤ R₁ / 2 →
            dist (Y a) a ≤ K₁ * ‖critical i a‖ ^ 2)) ∧
    (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∃ L : ℝ, 1 ≤ L ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ B : ℝ, 1 ≤ B ∧
        ∀ {n : ℕ}, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          ∀ a ∈ ball c (R₀ / (1 + δ)),
            critical n a ≠ 0 ∧ Contacts.Deep a n Q ∧ ‖dyn a (n + 1)‖ ≤ L ∧
            ‖Span.Powers.model n a‖ ≤ L) ∧
    (∀ (j : ℕ) {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∃ T : ℝ, 1 ≤ T ∧ ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
        ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          ∀ a ∈ ball c (R₀ / (1 + δ)),
            Span.Powers.sample n j a ≠ 0 ∧ ‖Span.Powers.sample n j a‖ ≤ T ∧
            ‖Span.Powers.sample n j a - critical j (Span.Powers.model n a)‖ ≤ ε ∧
            ‖critical j (Span.Powers.model n a)‖ ≤ T + ε) := by
  have hexc : c ∈ exceptional := interior_subset (hidden_eq ▸ hhid)
  have hout : c ∉ attracting := hexc.2
  refine ⟨?_, ?_, ?_⟩
  · intro B δ hB hδ
    obtain ⟨K₀, R₁, hK₀, hR₁, hball, hcl, hrec⟩ :=
      hidden_record_return_power_omission_uniform_quadratic_lock hinf hhid ⟨R₀, hR₀, hcl₀⟩ hB hδ
    have hcost_pos : 0 < Punctures.cost 2 1 := by
      have h1 := Punctures.cost_one (le_rfl : (1 : ℝ) ≤ 1) 2
      linarith
    refine ⟨Punctures.cost 2 1 * K₀, R₁, mul_pos hcost_pos (by linarith), hR₁, hball, hcl,
      fun n => Span.nearest hR₁ (hcl (n + 1)), ?_⟩
    intro i hirec Y hnear a ha
    obtain ⟨Z, hpull, _, hZquad⟩ := hrec i hirec
    have ha_closed : a ∈ closedBall c (R₁ / 2) := by
      rw [Metric.mem_closedBall]
      have hle : dist a c ≤ (1 + δ) * dist a c := le_mul_of_one_le_left dist_nonneg (by linarith)
      exact hle.trans ha
    have hmoves : dist (Y a) a ≤ Punctures.cost 2 1 * dist (Z a) a :=
      hnear.moves ha_closed le_rfl hpull
    have hZ : ‖Z a - a‖ ≤ K₀ * ‖critical i a‖ ^ 2 := (hZquad a ha).1
    rw [dist_eq_norm, dist_eq_norm] at hmoves
    rw [dist_eq_norm]
    calc ‖Y a - a‖ ≤ Punctures.cost 2 1 * ‖Z a - a‖ := hmoves
      _ ≤ Punctures.cost 2 1 * (K₀ * ‖critical i a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hZ hcost_pos.le
      _ = (Punctures.cost 2 1 * K₀) * ‖critical i a‖ ^ 2 := by ring
  · intro A δ hA hδ
    obtain ⟨L, hL1, hinner⟩ := Span.Powers.on_inner hA hδ
    refine ⟨L, hL1, fun Q hQ => ?_⟩
    obtain ⟨B, hB1, hB⟩ := hinner Q hQ
    refine ⟨B, hB1, fun {n} hdeep hdyn a ha => ?_⟩
    have ha_prox : (1 + δ) * dist a c ≤ Contacts.proximity c n := by
      have h1 : (1 + δ) * dist a c ≤ R₀ := Span.Powers.inside hδ ha
      exact h1.trans (hprox₀ n)
    obtain ⟨hcrit, hdeep_a, hdyn_a⟩ := hB hout hdeep hdyn ha_prox
    exact ⟨hcrit, hdeep_a, hdyn_a, Span.Powers.model_size hdyn_a⟩
  · intro j A δ hA hδ
    obtain ⟨T, hT1, hsamp⟩ := Span.Powers.sampling j hA hδ
    refine ⟨T, hT1, fun ε hε => ?_⟩
    obtain ⟨B, hB1, hB⟩ := hsamp ε hε
    refine ⟨B, hB1, ?_⟩
    filter_upwards [hB hout hnotA] with n hn hdeep hdyn a ha
    have ha_prox : a ∈ ball c (Contacts.proximity c n / (1 + δ)) := by
      refine ball_subset_ball ?_ ha
      exact div_le_div_of_nonneg_right (hprox₀ n) (by linarith)
    obtain ⟨hne, hle, herr⟩ := hn hdeep hdyn a ha_prox
    have hcrit_le : ‖critical j (Span.Powers.model n a)‖ ≤ T + ε := by
      have htri : ‖critical j (Span.Powers.model n a)‖ ≤
          ‖Span.Powers.sample n j a‖ +
            ‖Span.Powers.sample n j a - critical j (Span.Powers.model n a)‖ := by
        calc ‖critical j (Span.Powers.model n a)‖
            = ‖Span.Powers.sample n j a -
                (Span.Powers.sample n j a - critical j (Span.Powers.model n a))‖ := by ring_nf
          _ ≤ ‖Span.Powers.sample n j a‖ +
                ‖Span.Powers.sample n j a - critical j (Span.Powers.model n a)‖ := norm_sub_le _ _
      linarith
    exact ⟨hne, hle, herr, hcrit_le⟩

/-- Bundled Pass 166 `Periods.hidden` canonical `Span.Nearest` quadratic pinning +
fixed-macroscopic-disk `RescalePowerDisk` / `RescalePowerSampleDisk` / `RescalePowerModel` lock
(Cells 4–5). -/
@[expose] public def HiddenNearestPowerSampleLock (c : ℂ) : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧
    (∀ k : ℕ, Schottky.clear c R₀ k) ∧
    (∀ n : ℕ, R₀ ≤ Contacts.proximity c n) ∧
    (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
      ∃ K₁ R₁ : ℝ, 0 < K₁ ∧ 0 < R₁ ∧
        ball c R₁ ⊆ Periods.hidden ∧
        (∀ k : ℕ, Schottky.clear c R₁ k) ∧
        (∀ n : ℕ, ∃ Y : ℂ → ℂ, Span.Nearest c R₁ n Y) ∧
        (∀ i : ℕ, (∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖) →
          ∀ {Y : ℂ → ℂ}, Span.Nearest c R₁ i Y →
          ∀ {a : ℂ}, (1 + δ) * dist a c ≤ R₁ / 2 →
            dist (Y a) a ≤ K₁ * ‖critical i a‖ ^ 2)) ∧
    (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∃ L : ℝ, 1 ≤ L ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ B : ℝ, 1 ≤ B ∧
        ∀ {n : ℕ}, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          ∀ a ∈ ball c (R₀ / (1 + δ)),
            critical n a ≠ 0 ∧ Contacts.Deep a n Q ∧ ‖dyn a (n + 1)‖ ≤ L ∧
            ‖Span.Powers.model n a‖ ≤ L) ∧
    (∀ (j : ℕ) {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∃ T : ℝ, 1 ≤ T ∧ ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
        ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          ∀ a ∈ ball c (R₀ / (1 + δ)),
            Span.Powers.sample n j a ≠ 0 ∧ ‖Span.Powers.sample n j a‖ ≤ T ∧
            ‖Span.Powers.sample n j a - critical j (Span.Powers.model n a)‖ ≤ ε ∧
            ‖critical j (Span.Powers.model n a)‖ ≤ T + ε)

/-- Bundled Pass 166 universal `RescalePowerWindow` + `RescalePowerDisk` +
`RescalePowerSampleDisk` + `RescalePowerBlock` + `RescalePowerModel` + `RescalePowerApprox` lock
on all 5 open cells. -/
@[expose] public def PowerWindowDiskSampleApproxLock (c : ℂ) : Prop :=
  (∀ {k : ℕ} {A δ : ℝ}, 0 < k → 1 ≤ A → 0 < δ →
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        Contacts.proximity c (n - 1) < (1 + δ) * Contacts.proximity c (k * (n + 1) - 1)) ∧
  (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ B : ℝ, 1 ≤ B ∧
      ∀ {a : ℂ} {n : ℕ}, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (1 + δ) * dist a c ≤ Contacts.proximity c n →
        critical n a ≠ 0 ∧ Contacts.Deep a n Q ∧ ‖dyn a (n + 1)‖ ≤ L) ∧
  (∀ (k : ℕ) {A δ : ℝ}, 1 ≤ A → 0 < δ →
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧
      ∀ {a : ℂ} {n : ℕ}, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (1 + δ) * dist a c ≤ Contacts.proximity c n →
        (∀ j ≤ k, ‖dyn a (j * (n + 1))‖ ≤ T) ∧
        ∀ i < k * (n + 1), critical i a = 0 → ∃ j ≤ k, i + 1 = j * (n + 1)) ∧
  (∀ (k : ℕ) {A δ : ℝ}, 1 ≤ A → 0 < δ →
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧
      ∀ {a : ℂ} {n i : ℕ}, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (1 + δ) * dist a c ≤ Contacts.proximity c n → i < k * (n + 1) → critical i a = 0 →
        ∀ z : ℂ, (1 + δ) * dist z c ≤ Contacts.proximity c n → ‖dyn z (i + 1)‖ ≤ T) ∧
  (∀ (j : ℕ) {A δ : ℝ}, 1 ≤ A → 0 < δ →
    ∃ T : ℝ, 1 ≤ T ∧ ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ∀ a ∈ ball c (Contacts.proximity c n / (1 + δ)),
          Span.Powers.sample n j a ≠ 0 ∧ ‖Span.Powers.sample n j a‖ ≤ T ∧
          ‖Span.Powers.sample n j a - critical j (Span.Powers.model n a)‖ ≤ ε) ∧
  (∀ (k : ℕ) {A : ℝ}, 1 ≤ A →
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧
      ∀ {n j : ℕ}, critical n c ≠ 0 → Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A → j ≤ k →
        dist (critical (j * (n + 1)) c) c ≤ T * ‖critical n c‖ ^ 2 ∧
        ‖dyn c (j * (n + 1))‖ ≤ T) ∧
  (∀ (j : ℕ) {A : ℝ}, 1 ≤ A →
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧
      ∀ {n : ℕ}, critical n c ≠ 0 → Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ‖critical (Span.Powers.index n j) c‖ ≤ T * ‖critical n c‖ ∧
        ‖Span.Powers.sample n j c‖ ≤ T * A) ∧
  (∀ (j : ℕ) {A ε : ℝ}, 1 ≤ A → 0 < ε →
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {n : ℕ}, critical n c ≠ 0 → Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ‖Span.Powers.sample n j c - critical j (Span.Powers.model n c)‖ ≤ ε)

/-- Original Theorem 3 (All 5 Open Cells — Universal `RescalePowerWindow` + `RescalePowerDisk` +
`RescalePowerSampleDisk` + `RescalePowerBlock` + `RescalePowerModel` + `RescalePowerApprox` Lock):
Every `c ∈ exceptional` with `¬Ample c` unconditionally carries
`PowerWindowDiskSampleApproxLock c`. -/
public theorem not_ample_power_window_disk_sample_approx_lock
    {c : ℂ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c) :
    PowerWindowDiskSampleApproxLock c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k A δ hk hA hδ
    obtain ⟨B, hB1, hmult⟩ := Span.Powers.multiples hk hA hδ
    exact ⟨B, hB1, hmult hexc.2 hnotA⟩
  · intro A δ hA hδ
    obtain ⟨L, hL1, hinner⟩ := Span.Powers.on_inner hA hδ
    refine ⟨L, hL1, fun Q hQ => ?_⟩
    obtain ⟨B, hB1, hB⟩ := hinner Q hQ
    exact ⟨B, hB1, fun hdeep hdyn ha => hB hexc.2 hdeep hdyn ha⟩
  · intro k A δ hA hδ
    obtain ⟨B, T, hB1, hT1, hdisk⟩ := Span.Powers.disk k hA hδ
    exact ⟨B, T, hB1, hT1, fun hdeep hdyn ha => hdisk hexc.2 hdeep hdyn ha⟩
  · intro k A δ hA hδ
    obtain ⟨B, T, hB1, hT1, hcirc⟩ := Span.Powers.on_circle k hA hδ
    exact ⟨B, T, hB1, hT1, fun hdeep hdyn ha hi hcrit => hcirc hexc.2 hdeep hdyn ha hi hcrit⟩
  · intro j A δ hA hδ
    obtain ⟨T, hT1, hsamp⟩ := Span.Powers.sampling j hA hδ
    refine ⟨T, hT1, fun ε hε => ?_⟩
    obtain ⟨B, hB1, hB⟩ := hsamp ε hε
    exact ⟨B, hB1, hB hexc.2 hnotA⟩
  · intro k A hA
    obtain ⟨B, T, hB1, hT1, hblk⟩ := Span.Powers.blocks k hA
    exact ⟨B, T, hB1, hT1, fun hcrit hdeep hdyn hj => hblk hcrit hdeep hdyn hj⟩
  · intro j A hA
    obtain ⟨B, T, hB1, hT1, hsb⟩ := Span.Powers.sample_bound j hA
    exact ⟨B, T, hB1, hT1, fun hcrit hdeep hdyn => hsb hcrit hdeep hdyn⟩
  · intro j A ε hA hε
    obtain ⟨B, hB1, happ⟩ := Span.Powers.approximate j hA hε
    exact ⟨B, hB1, fun hcrit hdeep hdyn => happ hcrit hdeep hdyn⟩

/-- Original Theorem 4 (Upgraded Exact 5-Cell Reduction with Pass 166 Cell 1 `Contacts.Gap` +
`Punctures.Bunch` + Unbounded `‖dyn c (period (U k))‖` Blowup, Universal
`PowerWindowDiskSampleApproxLock`, and Cells 4–5 Canonical `Span.Nearest` Quadratic Pinning +
Fixed-Macroscopic-Disk `RescalePowerDisk`/`SampleDisk`/`Model` Lock):
Upgrades Pass 165's `volume_infiniteReturns_eq_zero_iff_fivefold_twice_margin_floor_power_barrier_cells`. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_bunch_dyn_blowup_nearest_power_sample_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c) ∨
          BoundaryHuggingMacroscopicWindowPeer c) ∧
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
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c} = 0 ∧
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
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c} = 0 ∧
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
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c} = 0 ∧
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
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c} = 0 ∧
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
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_twice_margin_floor_power_barrier_cells]
  have h1 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c) ∨
          BoundaryHuggingMacroscopicWindowPeer c) ∧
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
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c) ∨
          BoundaryHuggingMacroscopicWindowPeer c) ∧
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
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hpeer, hmac, hsibh, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb⟩
      have hexc : c ∈ exceptional := frontier_subset hrem.1
      refine ⟨hinf, hrem, hpeer, hmac, ?_, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb,
        not_ample_power_window_disk_sample_approx_lock hexc hnotA⟩
      rcases hsibh with ⟨hsi, htw⟩ | hbh
      · exact Or.inl ⟨hsi, htw, strictInteriorMacroscopicWindowPeer_bunch_and_dyn_blowup hexc.2 hnotA hsi⟩
      · exact Or.inr hbh
    · rintro ⟨hinf, hrem, hpeer, hmac, hsibh, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, _⟩
      refine ⟨hinf, hrem, hpeer, hmac, ?_, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb⟩
      rcases hsibh with ⟨hsi, htw, _⟩ | hbh
      · exact Or.inl ⟨hsi, htw⟩
      · exact Or.inr hbh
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
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb⟩
      have hexc : c ∈ exceptional := frontier_subset hrem.1
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb,
        not_ample_power_window_disk_sample_approx_lock hexc hnotA⟩
    · rintro ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, _⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb⟩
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
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb⟩
      have hexc : c ∈ exceptional := frontier_subset hrem.1
      exact ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb,
        not_ample_power_window_disk_sample_approx_lock hexc hnotA⟩
    · rintro ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb⟩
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
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf⟩
      have hexc : c ∈ exceptional := interior_subset (hidden_eq ▸ hhid)
      have ⟨R₀, _, hR₀, _, _, hcl₀, hprox₀, _⟩ := hhm
      obtain ⟨hpin, hinner, hsamp⟩ :=
        hidden_nearest_quadratic_pinning_and_macroscopic_power_sample_lock hinf hhid hnotA hR₀ hcl₀ hprox₀
      exact ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf,
        not_ample_power_window_disk_sample_approx_lock hexc hnotA,
        ⟨R₀, hR₀, hcl₀, hprox₀, hpin, hinner, hsamp⟩⟩
    · rintro ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, _, _⟩
      exact ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf⟩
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
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf⟩
      have hexc : c ∈ exceptional := interior_subset (hidden_eq ▸ hhid)
      have ⟨R₀, _, hR₀, _, _, hcl₀, hprox₀, _⟩ := hhm
      obtain ⟨hpin, hinner, hsamp⟩ :=
        hidden_nearest_quadratic_pinning_and_macroscopic_power_sample_lock hinf hhid hnotA hR₀ hcl₀ hprox₀
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf,
        not_ample_power_window_disk_sample_approx_lock hexc hnotA,
        ⟨R₀, hR₀, hcl₀, hprox₀, hpin, hinner, hsamp⟩⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, _, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf⟩
  rw [h1, h2, h3, h4, h5]

end MandelbrotArea.QuadTransferKoebeBunchDynBlowupNearestPowerSampleBridge
