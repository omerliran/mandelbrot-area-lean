module

public import MandelbrotArea.QuadTransferKoebeHiddenPowerOmissionCrowdFreeBridge
public import MandelbrotArea.SurgeryMarginFloor
public import MandelbrotArea.SurgeryTwiceEstimate
public import MandelbrotArea.SurgeryOptimalProductObstruction
public import MandelbrotArea.SurgeryOptimalProductRetreat
public import MandelbrotArea.RescalePowerBarrier
public import MandelbrotArea.RescalePowerFlat
public import MandelbrotArea.RescalePowerExclude
public import MandelbrotArea.RescaleFreeDrop
public import MandelbrotArea.RescaleFreeGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 165: Cell 1 `Twice.Window` + Unconditional `¬Visits.Low`, Cells 4–5 Exponential-Free Polynomial Dynamical Floor + `free_unbounded` Multiplier Blowup, and Universal `PowerBarrier` / `PowerFlat` / `PowerExclude` / `FreeDrop` / `OptimalProduct` Locks

Building directly on Pass 164 (`QuadTransferKoebeHiddenPowerOmissionCrowdFreeBridge.lean`, `ce57843`),
this module exploits eight previously unused prebuilt non-`Missing`, non-`NoTwelve` complex-plane
modules (`SurgeryMarginFloor`, `SurgeryOptimalProductObstruction`, `SurgeryOptimalProductRetreat`,
`RescalePowerBarrier`, `RescalePowerFlat`, `RescalePowerExclude`, `RescaleFreeDrop`, and
`RescaleFreeGrowth`):

1. **Original Theorem 1 (`strictInterior_twice_window` & `strictInteriorMacroscopicWindowPeer_twice_window_and_unconditional_not_low` — Cell 1):**
   Every active `StrictInteriorMacroscopicWindowPeer` scale `(U k, r k)` with margin `ε > 0`
   unconditionally carries `Surgery.Twice.Window c (U k) 0 (min ε 1) 1` and
   `Surgery.Twice.Choice c (period (U k)) (U k) (min ε 1) 1`. Pairing this with
   `Surgery.Twice.obstruction` upgrades Pass 136's Half-B-conditional `¬Visits.Low` to an
   **unconditional** failure of `Visits.Low c A (period (U k))` for **every** `A > 0` (and hence
   `∃ i < period (U k), A * ‖dyn c i‖ < ‖dyn c (period (U k))‖` for every `A ≥ 1`).

2. **Original Theorem 2 (`hidden_macroscopic_poly_dyn_floor_and_free_unbounded_lock` — Cells 4–5 `Periods.hidden`):**
   - **Exponential-free polynomial dynamical floor:** Sending `n → ∞` and `A → 0+` in
     `Surgery.Margin.lower` eliminates the exponential factor completely and proves
     `1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖` for **every** `x ∈ ball c R₁` and **every** `i : ℕ`.
   - **Macroscopic `RescaleFreeGrowth.free_unbounded` lock:** On `ball c R₁` with global clearance
     `∀ k, Schottky.clear c R₁ k`, for every
     `δ > 0, B ≥ 1, K > 0`, eventually any pullback `Pull c R₁ (j + 1) W` (`j ≤ n`) meeting
     `critical i a` (`i ≤ n`, `∀ y ∈ zeros c n, ‖critical i c‖ ^ 2 ≤ B * dist y c`) at any `a` with
     `(1 + δ) * dist a c ≤ R₁` forces `K < ‖mulAt c (W c) (j + 1)‖`.

3. **Original Theorem 3 (`not_ample_power_barrier_flat_free_drop_optimal_product_lock` — All 5 Open Cells):**
   Unconditionally bridges `Span.Powers.barrier` (`RescalePowerBarrier`), `Span.Powers.boundary`
   (`RescalePowerFlat`), `Span.Powers.exclude` (`RescalePowerExclude`), `Span.free_drop`
   (`RescaleFreeDrop`), `Surgery.OptimalProduct.obstruction`, and `Surgery.OptimalProduct.retreat`.

4. **Original Theorem 4 (`volume_infiniteReturns_eq_zero_iff_fivefold_twice_margin_floor_power_barrier_cells`):**
   Upgrades Pass 164's exact 5-cell equivalence cleanly across all 5 open cells.
-/

namespace MandelbrotArea.QuadTransferKoebeTwiceMarginFloorPowerBarrierBridge

noncomputable section

open scoped Topology Real ENNReal
open MeasureTheory Filter Set Metric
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

private lemma window_separates_le_period_centers {U W : ↑components} {R : ℝ}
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
yields both `Surgery.Twice.Window c H 0 (min ε 1) 1` and
`Surgery.Twice.Choice c (period H) H (min ε 1) 1`. -/
public theorem strictInterior_twice_window
    {c : ℂ} {H : ↑components} {ε R : ℝ}
    (hout : c ∉ attracting) (hε : 0 < ε) (hR : 0 < R)
    (hwin : Punctures.Shape.Window H R)
    (hdist : dist c (central H).val ≤ (4 / (1 + ε)) * R) :
    Surgery.Twice.Window c H 0 (min ε 1) 1 ∧
      Surgery.Twice.Choice c (period H) H (min ε 1) 1 := by
  set δ : ℝ := min ε 1
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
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
  have hfirst : Cluster.Nearest c (period H) H := by
    refine ⟨le_rfl, fun G hper => ?_⟩
    by_cases hGH : G = H
    · subst hGH; exact le_rfl
    · have hsep := window_separates_le_period_centers hwin hper hGH
      have htri := dist_triangle (central G).val c (central H).val
      rw [dist_comm (central G).val c] at htri
      linarith
  have hinitial : Schottky.clear c ((1 + δ) * dist c (central H).val) (period H - 1) := by
    intro t ht j hj
    have ht8 : t ∈ ball (central H).val (8 * R) := by
      rw [Metric.mem_ball] at ht ⊢
      have htri := dist_triangle t c (central H).val
      linarith
    exact hwin.free t ht8 j hj
  have hcore : Schottky.clear c (dist c (central H).val / 2) (period H + 0) := by
    intro t ht j hj
    rw [Nat.add_zero] at hj
    have hpos : 0 < dist c (central H).val := center_dist_pos hout H
    have ht8 : t ∈ ball (central H).val (8 * R) := by
      rw [Metric.mem_ball] at ht ⊢
      have htri := dist_triangle t c (central H).val
      linarith
    have hne : t ≠ (central H).val := by
      intro heq
      rw [heq, Metric.mem_ball, dist_comm] at ht
      linarith
    have hper_pos : 0 < period H := period_pos H
    by_cases hjlt : j < period H - 1
    · exact hwin.free t ht8 j hjlt
    · have hjeq : j = period H - 1 := by omega
      subst hjeq
      intro hcrit
      exact hne (hwin.only t ht8 hcrit)
  have hcounted : ∃ I : Finset ↑components, I.card ≤ 1 ∧
      Surgery.Windows.Covers c (period H + 0) ((1 + δ) * dist c (central H).val) I := by
    refine ⟨{H}, by simp, fun G hper hGdist => ?_⟩
    rw [Nat.add_zero] at hper
    rw [Finset.mem_singleton]
    by_contra hne
    have hsep := window_separates_le_period_centers hwin hper hne
    have htri := dist_triangle (central G).val c (central H).val
    rw [dist_comm (central G).val c] at htri
    linarith
  have hW : Surgery.Twice.Window c H 0 δ 1 :=
    ⟨hout, hδ0, hδ1, Nat.zero_le _, hfirst, hinitial, hcore, hcounted⟩
  have hC : Surgery.Twice.Choice c (period H) H δ 1 := by
    obtain ⟨I, hIcard, hIcov⟩ := hcounted
    refine ⟨hout, hδ0, hδ1, hfirst, hinitial, ?_, I, hIcard, ?_⟩
    · simpa [Nat.add_zero] using hcore
    · intro G hGper hGdist
      exact hIcov G (by simpa [Nat.add_zero] using hGper) hGdist
  exact ⟨hW, hC⟩

/-- Bundled Cell 1 `Surgery.Twice.Window` + unconditional `¬Visits.Low` lock on
`StrictInteriorMacroscopicWindowPeer`. -/
@[expose] public def StrictInteriorTwiceWindowNotLowLock (c : ℂ) : Prop :=
  ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
    0 < ε ∧
    (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun k => period (U k)) atTop atTop ∧
    (∃ᶠ k in atTop,
      0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
      Surgery.Twice.Window c (U k) 0 (min ε 1) 1 ∧
      Surgery.Twice.Choice c (period (U k)) (U k) (min ε 1) 1) ∧
    (∀ {A : ℝ}, 0 < A →
      ∀ᶠ k in atTop,
        0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ¬Visits.Low c A (period (U k))) ∧
    (∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ k in atTop,
        0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ∃ i < period (U k), A * ‖dyn c i‖ < ‖dyn c (period (U k))‖)

/-- Original Theorem 1 (Cell 1 — Unconditional `Surgery.Twice.Window` & `¬Visits.Low` Lock):
On every `c ∉ attracting` with `¬Ample c` and `StrictInteriorMacroscopicWindowPeer c`,
the witnessing strict-interior scales unconditionally carry `Surgery.Twice.Window c (U k) 0 (min ε 1) 1`
and fail `Visits.Low c A (period (U k))` for every `A > 0`. -/
public theorem strictInteriorMacroscopicWindowPeer_twice_window_and_unconditional_not_low
    {c : ℂ} (hout : c ∉ attracting) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    StrictInteriorTwiceWindowNotLowLock c := by
  obtain ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩ := hsi
  set δ : ℝ := min ε 1
  have hδ0 : 0 < δ := lt_min hε one_pos
  have hfreqW : ∃ᶠ k in atTop,
      0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
      Surgery.Twice.Window c (U k) 0 δ 1 ∧
      Surgery.Twice.Choice c (period (U k)) (U k) δ 1 :=
    (hfreq.and_eventually hwin).mono fun k ⟨⟨hrk, hdk⟩, hwk⟩ => by
      obtain ⟨hW, hC⟩ := strictInterior_twice_window hout hε hrk hwk hdk
      exact ⟨hrk, hdk, hW, hC⟩
  have hnotLow : ∀ {A : ℝ}, 0 < A →
      ∀ᶠ k in atTop,
        0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ¬Visits.Low c A (period (U k)) := by
    intro A hA
    have hobs := hper.eventually (Surgery.Twice.obstruction hout hnotA hA hδ0 1)
    filter_upwards [hwin, hobs] with k hwk hok hrk hdk hlow
    have hW := (strictInterior_twice_window hout hε hrk hwk hdk).1
    exact hok (U k) 0 rfl (by simpa [Nat.add_zero] using hlow) hW
  have hstrictRatio : ∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ k in atTop,
        0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ∃ i < period (U k), A * ‖dyn c i‖ < ‖dyn c (period (U k))‖ := by
    intro A hA
    filter_upwards [hnotLow (by linarith : (0 : ℝ) < A)] with k hk hrk hdk
    have hnl := hk hrk hdk
    unfold Visits.Low at hnl
    push Not at hnl
    obtain ⟨i, hile, hilt⟩ := hnl
    have hine : i ≠ period (U k) := by
      intro heq
      subst heq
      have hle : ‖dyn c (period (U k))‖ ≤ A * ‖dyn c (period (U k))‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hA
      linarith
    exact ⟨i, lt_of_le_of_ne hile hine, hilt⟩
  exact ⟨ε, U, r, hε, hwin, hr0, hper, hfreqW, hnotLow, hstrictRatio⟩

/-- Original Theorem 2 (Cells 4–5 `Periods.hidden` — Exponential-Free Polynomial Dynamical Floor &
Macroscopic `RescaleFreeGrowth.free_unbounded` Multiplier Blowup Lock):
On every `c ∉ attracting` with `¬Ample c` and global clearance `∀ k, Schottky.clear c R₁ k`
(`0 < R₁`), proves:
1. `1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖` for every `x ∈ ball c R₁` and every `i : ℕ`.
2. For every `δ > 0, B ≥ 1, K > 0`, eventually any pullback `Pull c R₁ (j + 1) W` (`j ≤ n`)
   meeting `critical i a` (`i ≤ n`, `∀ y ∈ zeros c n, ‖critical i c‖ ^ 2 ≤ B * dist y c`) at any `a` with
   `(1 + δ) * dist a c ≤ R₁` forces `K < ‖mulAt c (W c) (j + 1)‖`. -/
public theorem hidden_macroscopic_poly_dyn_floor_and_free_unbounded_lock
    {c : ℂ} {R₁ : ℝ} (hout : c ∉ attracting) (hnotA : ¬Ample c) (hR₁ : 0 < R₁)
    (hcl : ∀ k : ℕ, Schottky.clear c R₁ k) :
    (∀ x ∈ ball c R₁, ∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖) ∧
    (∀ {δ B K : ℝ}, 0 < δ → 1 ≤ B → 0 < K →
      ∀ᶠ n in atTop, ∀ {a : ℂ} {i j : ℕ} {W : ℂ → ℂ},
        (1 + δ) * dist a c ≤ R₁ → i ≤ n → j ≤ n →
        (∀ y ∈ zeros c n, ‖critical i c‖ ^ 2 ≤ B * dist y c) →
        Pull c R₁ (j + 1) W → W a = critical i a →
        K < ‖mulAt c (W c) (j + 1)‖) := by
  constructor
  · intro x hx i
    have hdx : dist c x < R₁ := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hx
    have hsub_pos : 0 < R₁ - dist c x := sub_pos.mpr hdx
    set y : ℝ := ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖
    have hy_nonneg : 0 ≤ y := by positivity
    have hexp_le : ∀ A : ℝ, 0 < A → 1 ≤ Real.exp A * y := by
      intro A hA
      have hden_pos : 0 < A * (R₁ - dist c x) := mul_pos hA hsub_pos
      obtain ⟨n, hn⟩ := exists_nat_ge (max (i : ℝ) (10 ^ 24 * R₁ * (i : ℝ) / (A * (R₁ - dist c x))))
      have hi_le : i ≤ n := by
        have : (i : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn
        exact_mod_cast this
      have hr : 10 ^ 24 * R₁ * (i : ℝ) ≤ A * (n : ℝ) * (R₁ - dist c x) := by
        have hdiv : 10 ^ 24 * R₁ * (i : ℝ) / (A * (R₁ - dist c x)) ≤ (n : ℝ) :=
          (le_max_right _ _).trans hn
        have hmul := (div_le_iff₀ hden_pos).mp hdiv
        linarith
      exact Surgery.Margin.lower hout (hcl n) hdx hi_le hA.le hr
    by_contra hlt
    push Not at hlt
    rcases eq_or_lt_of_le hy_nonneg with hy0 | hypos
    · have h1 := hexp_le 1 one_pos
      rw [← hy0, mul_zero] at h1
      linarith
    · have hinv_gt : 1 < 1 / y := (one_lt_div hypos).mpr hlt
      have hlog_pos : 0 < Real.log (1 / y) := Real.log_pos hinv_gt
      set A : ℝ := Real.log (1 / y) / 2
      have hA_pos : 0 < A := half_pos hlog_pos
      have h1 := hexp_le A hA_pos
      have hexp_lt : Real.exp A < 1 / y := by
        calc Real.exp A < Real.exp (Real.log (1 / y)) :=
              Real.exp_lt_exp.mpr (by dsimp only [A]; linarith)
          _ = 1 / y := Real.exp_log (by positivity)
      have hprod_lt : Real.exp A * y < 1 := by
        calc Real.exp A * y < (1 / y) * y := mul_lt_mul_of_pos_right hexp_lt hypos
          _ = 1 := one_div_mul_cancel hypos.ne'
      linarith
  · intro δ B K hδ hB hK
    filter_upwards [Span.free_unbounded hout hnotA hδ hB hK] with n hn
    intro a i j W ha hi hj hzeros hpull hWa
    exact hn hR₁ (hcl (n + 1)) ha hi hj hzeros hpull hWa

/-- Bundled Pass 165 exponential-free polynomial dynamical floor + `free_unbounded` lock on
`Periods.hidden` (Cells 4–5). -/
@[expose] public def HiddenPolyDynFloorFreeUnboundedLock (c : ℂ) : Prop :=
  ∃ R₁ : ℝ, 0 < R₁ ∧
    ball c R₁ ⊆ Periods.hidden ∧
    (∀ k : ℕ, Schottky.clear c R₁ k) ∧
    (∀ x ∈ ball c R₁, ∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖) ∧
    (∀ {δ B K : ℝ}, 0 < δ → 1 ≤ B → 0 < K →
      ∀ᶠ n in atTop, ∀ {a : ℂ} {i j : ℕ} {W : ℂ → ℂ},
        (1 + δ) * dist a c ≤ R₁ → i ≤ n → j ≤ n →
        (∀ y ∈ zeros c n, ‖critical i c‖ ^ 2 ≤ B * dist y c) →
        Pull c R₁ (j + 1) W → W a = critical i a →
        K < ‖mulAt c (W c) (j + 1)‖)

/-- Bundled Pass 165 universal `PowerBarrier` + `PowerFlat` + `PowerExclude` + `FreeDrop` +
`OptimalProduct` lock on all 5 open cells. -/
@[expose] public def PowerBarrierFlatFreeDropOptimalLock (c : ℂ) : Prop :=
  (∀ (k : ℕ) {A δ : ℝ}, 1 ≤ A → 0 < δ →
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ∀ (a : ℂ) (i : ℕ), i < k * (n + 1) → critical i a = 0 →
          Contacts.proximity c n < (1 + δ) * dist a c) ∧
  (∀ {A δ ε : ℝ} {y : ℂ}, 1 ≤ A → 0 < δ → 0 < ε → y ∈ frontier MandelbrotArea.M →
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        dist (Span.Powers.model n c) y < r →
        ∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c n →
          dist (Span.Powers.model n a) (Span.Powers.model n c) < ε) ∧
  (∀ {A δ : ℝ} {j : ℕ} {y : ℂ}, 1 ≤ A → 0 < δ → critical j y ≠ 0 →
    ∃ B r d : ℝ, 1 ≤ B ∧ 0 < r ∧ 0 < d ∧
      ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        dist (Span.Powers.model n c) y < r →
        ∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c n →
          d ≤ ‖critical j (Span.Powers.model n a)‖) ∧
  (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : ℝ}, 0 < K →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Gap.Shielded c n B → m ≤ n →
        (1 + δ) * Contacts.proximity c (n + 1 + m) ≤ Contacts.proximity c n →
        ∃ (z : ℂ) (j : ℕ), j ≤ m ∧ (quad c)^[j + 1] z = 0 ∧
          ‖z‖ ≤ C * ‖critical n c‖ ∧ Ramified.comparable c z (j + 1) C ∧
          K < ‖mulAt c z (j + 1)‖) ∧
  (∀ {δ A H : ℝ}, 0 < δ → Span.scaleCost ≤ A → 2 ≤ H →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : ℝ}, 0 < D →
      ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ∃ i j, 2 * (i + j) + 1 < n ∧
          Surgery.ResidualProduct.Short c n i j A H C ∧
          Surgery.OptimalProduct.Best c n i j (C * A)) ∧
  (∀ {δ B : ℝ} {q : ℕ}, 0 < δ → 1 ≤ B → 0 < q →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j ≤ n, Gap.Shielded c j B →
        ∃ r ≤ j, q * (r + 1) ≤ n + 1 ∧ ‖critical r c‖ ≤ C * ‖critical j c‖)

/-- Original Theorem 3 (All 5 Open Cells — Universal `PowerBarrier` + `PowerFlat` +
`PowerExclude` + `FreeDrop` + `OptimalProduct` Lock):
Every `c ∈ exceptional` with `¬Ample c` unconditionally carries
`PowerBarrierFlatFreeDropOptimalLock c`. -/
public theorem not_ample_power_barrier_flat_free_drop_optimal_product_lock
    {c : ℂ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c) :
    PowerBarrierFlatFreeDropOptimalLock c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k A δ hA hδ
    obtain ⟨B, hB1, hbar⟩ := Span.Powers.barrier k hA hδ
    exact ⟨B, hB1, hbar hexc.2 hnotA⟩
  · intro A δ ε y hA hδ hε hy
    obtain ⟨B, r, hB1, hr, hbd⟩ := Span.Powers.boundary hA hδ hε hy
    exact ⟨B, r, hB1, hr, hbd hexc.2 hnotA⟩
  · intro A δ j y hA hδ hy
    obtain ⟨B, r, d, hB1, hr, hd, hex⟩ := Span.Powers.exclude hA hδ hy
    exact ⟨B, r, d, hB1, hr, hd, hex hexc.2 hnotA⟩
  · intro δ B hδ hB
    obtain ⟨C, hC1, hfd⟩ := Span.free_drop hδ hB
    exact ⟨C, hC1, fun {K} hK => hfd hexc.2 hnotA K hK⟩
  · intro δ A H hδ hA hH
    obtain ⟨C, hC1, hobs⟩ := Surgery.OptimalProduct.obstruction hδ hA hH
    exact ⟨C, hC1, fun {D} hD => hobs hexc hnotA hD⟩
  · intro δ B q hδ hB hq
    obtain ⟨C, hC1, hret⟩ := Surgery.OptimalProduct.retreat hδ hB q hq
    exact ⟨C, hC1, hret hexc.2 hnotA⟩

/-- Original Theorem 4 (Upgraded Exact 5-Cell Reduction with Pass 165 Cell 1 `Twice.Window` /
Unconditional `¬Visits.Low`, Universal `PowerBarrier` / `PowerFlat` / `PowerExclude` /
`FreeDrop` / `OptimalProduct` Lock, and Cells 4–5 Exponential-Free Polynomial Dynamical Floor +
`free_unbounded` Multiplier Blowup):
Upgrades Pass 164's `volume_infiniteReturns_eq_zero_iff_fivefold_power_omission_crowd_free_cells`. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_twice_margin_floor_power_barrier_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        PowerBarrierFlatFreeDropOptimalLock c} = 0 ∧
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
        PowerBarrierFlatFreeDropOptimalLock c} = 0 ∧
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
        PowerBarrierFlatFreeDropOptimalLock c} = 0 ∧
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
        HiddenPolyDynFloorFreeUnboundedLock c} = 0 ∧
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
        HiddenPolyDynFloorFreeUnboundedLock c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_power_omission_crowd_free_cells]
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
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        PowerBarrierFlatFreeDropOptimalLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hpeer, hmac, hsibh, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf⟩
      have hexc : c ∈ exceptional := frontier_subset hrem.1
      refine ⟨hinf, hrem, hpeer, hmac, ?_, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf,
        not_ample_power_barrier_flat_free_drop_optimal_product_lock hexc hnotA⟩
      rcases hsibh with hsi | hbh
      · exact Or.inl ⟨hsi,
          strictInteriorMacroscopicWindowPeer_twice_window_and_unconditional_not_low
            hexc.2 hnotA hsi⟩
      · exact Or.inr hbh
    · rintro ⟨hinf, hrem, hpeer, hmac, hsibh, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, _⟩
      refine ⟨hinf, hrem, hpeer, hmac, ?_, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf⟩
      rcases hsibh with ⟨hsi, _⟩ | hbh
      · exact Or.inl hsi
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
        RescaleFreeCrowdCircuitLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        PowerBarrierFlatFreeDropOptimalLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf,
        not_ample_power_barrier_flat_free_drop_optimal_product_lock (frontier_subset hrem.1) hnotA⟩
    · rintro ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, _⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf⟩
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
        RescaleFreeCrowdCircuitLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        PowerBarrierFlatFreeDropOptimalLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf,
        not_ample_power_barrier_flat_free_drop_optimal_product_lock (frontier_subset hrem.1) hnotA⟩
    · rintro ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hms, hzd, hnp1, hnp2, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf⟩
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
        HiddenPowerOmissionQuadraticLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        HiddenPolyDynFloorFreeUnboundedLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo⟩
      have hexc : c ∈ exceptional := interior_subset (hidden_eq ▸ hhid)
      have ⟨⟨R₁, η, hR₁, _, _, hball, hcl, _, _⟩, _⟩ := hhhs
      obtain ⟨hpoly, hfree⟩ :=
        hidden_macroscopic_poly_dyn_floor_and_free_unbounded_lock hexc.2 hnotA hR₁ hcl
      exact ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo,
        not_ample_power_barrier_flat_free_drop_optimal_product_lock hexc hnotA,
        ⟨R₁, hR₁, hball, hcl, hpoly, hfree⟩⟩
    · rintro ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, _, _⟩
      exact ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo⟩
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
        HiddenPowerOmissionQuadraticLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        HiddenPolyDynFloorFreeUnboundedLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo⟩
      have hexc : c ∈ exceptional := interior_subset (hidden_eq ▸ hhid)
      have ⟨⟨R₁, η, hR₁, _, _, hball, hcl, _, _⟩, _⟩ := hhhs
      obtain ⟨hpoly, hfree⟩ :=
        hidden_macroscopic_poly_dyn_floor_and_free_unbounded_lock hexc.2 hnotA hR₁ hcl
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo,
        not_ample_power_barrier_flat_free_drop_optimal_product_lock hexc hnotA,
        ⟨R₁, hR₁, hball, hcl, hpoly, hfree⟩⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, _, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo⟩
  rw [h1, h2, h3, h4, h5]

end
end MandelbrotArea.QuadTransferKoebeTwiceMarginFloorPowerBarrierBridge
