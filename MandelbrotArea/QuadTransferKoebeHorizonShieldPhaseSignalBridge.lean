module

public import MandelbrotArea.QuadTransferKoebeContactCoverageFlowPeriodReadoutBridge
public import MandelbrotArea.ContactBranch
public import MandelbrotArea.ContactCount
public import MandelbrotArea.ContactMoments
public import MandelbrotArea.ContactPaths
public import MandelbrotArea.ContactPhase
public import MandelbrotArea.ContactResolution
public import MandelbrotArea.SurgeryHorizonCoverage
public import MandelbrotArea.SurgeryDepthPeriod
public import MandelbrotArea.SurgeryShieldPeriod
public import MandelbrotArea.SurgeryShieldUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 174: Cell 1 ContactPhase Dichotomy Elimination + MacroscopicWindow Signal/Price Blowup,
Cells 4–5 ContactBranch Fixed-Point Exclusion + SurgeryShieldUniform.extension + ContactCount.ratio_hits,
and Universal SurgeryHorizonCoverage + SurgeryShieldPeriod.absolute + ContactResolution + ContactPaths Lock

Building directly on Pass 173 (QuadTransferKoebeContactCoverageFlowPeriodReadoutBridge.lean, 8ccea2a),
this module bridges ten prebuilt non-Missing complex-plane modules: ContactBranch, ContactCount,
ContactMoments, ContactPaths, ContactPhase, ContactResolution, SurgeryHorizonCoverage,
SurgeryDepthPeriod, SurgeryShieldPeriod, and SurgeryShieldUniform.
-/

namespace MandelbrotArea.QuadTransferKoebeHorizonShieldPhaseSignalBridge
noncomputable section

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
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Contraction.Carve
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
open MandelbrotArea.QuadTransferKoebeBunchDynBlowupNearestPowerSampleBridge
open MandelbrotArea.QuadTransferKoebeHiddenModelRigiditySurgeryFoldBridge
open MandelbrotArea.QuadTransferKoebeBoundaryClusterModelProductLiftBridge
open MandelbrotArea.QuadTransferKoebeStrictInteriorUnshieldedModelLogDerivProductBridge
open MandelbrotArea.QuadTransferKoebeStrictInteriorShiftedBoundaryTubeWallsBarrierBridge
open MandelbrotArea.QuadTransferKoebeAllWallsSamePeriodTerminalBarrierBridge
open MandelbrotArea.QuadTransferKoebeWallCoreEqualMinimumBarrierContactBridge
open MandelbrotArea.QuadTransferKoebeContactCoverageFlowPeriodReadoutBridge

/-- Bundled Pass 174 Cell 1 (`StrictInteriorMacroscopicWindowPeer`) `ContactPhase.phase_alternative`
dichotomy elimination: Pass 166's unconditional `‖dyn c (period (U k))‖` blowup kills the first
disjunct, forcing an earlier gauge companion for every bounded-phase preimage of `0`. -/
@[expose] public def StrictInteriorPhaseCompanionLock (c : ℂ) : Prop :=
  ∃ (ε : ℝ), 0 < ε ∧
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k) ∧
      (∀ {A K : ℝ}, 0 < A → 1 ≤ K →
        ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ∀ x : ℂ, (quad c)^[period (U k) - 1] x = 0 →
            Rigidity.phaseValue c (period (U k) - 1) x ≤ A →
            ∃ y : ℂ, Preimages.Earlier c (period (U k) - 1) y ∧
              ‖gauge c x y (period (U k) - 1)‖ ≤ A + 10 ^ 122 * (32 * K * A) ^ 2)

/-- Bundled Pass 174 Cell 1 (ALL of `MacroscopicWindowPeer`, covering both strict-interior and
boundary-hugging subcases) `ContactResolution.signal` + `ContactCoverage.failure` price blowup. -/
@[expose] public def MacroscopicWindowSignalPriceBlowupLock (c : ℂ) : Prop :=
  ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
    (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun k => period (U k)) atTop atTop ∧
    (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val < 4 * r k) ∧
    (∀ k : ℕ, 0 < r k → dist c (central (U k)).val < 4 * r k →
      LocalSize.Signal c (period (U k) - 1) (8 * r k)) ∧
    (∀ B : ℝ, 1 ≤ B →
      ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val < 4 * r k →
        B < LocalSize.price c (period (U k)) (16 * r k))

/-- Original Theorem 1a (Cell 1 — `StrictInteriorMacroscopicWindowPeer` `ContactPhase.phase_alternative`
Dichotomy Elimination): Unconditional `‖dyn c (period (U k))‖` blowup eliminates the
`Deep ∧ ‖dyn c (period (U k))‖ ≤ 8 * A` branch, forcing an earlier gauge companion. -/
public theorem strictInteriorMacroscopicWindowPeer_phase_companion_lock
    {c : ℂ} (hrem : c ∈ remainingBoundary) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    StrictInteriorPhaseCompanionLock c := by
  have hout : c ∉ attracting := (frontier_subset hrem.1).2
  obtain ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩ := hsi
  have hper1 : ∀ᶠ k in atTop, 1 ≤ period (U k) := hper.eventually_ge_atTop 1
  have hδ0 : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨ε, hε, U, r, hwin, hr0, hper, hfreq, ?_⟩
  intro A K hA hK
  have h8A : 0 < 8 * A := by linarith
  have hdyn_ev : ∀ᶠ k in atTop,
      0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
        8 * A < ‖dyn c (period (U k))‖ := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq_bad : ∃ᶠ k in atTop,
        Punctures.Shape.Window (U k) (r k) ∧
        0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
        ‖dyn c (period (U k))‖ ≤ 8 * A := by
      refine (hnot.and_eventually hwin).mono ?_
      intro k ⟨hbad, hwk⟩
      push Not at hbad
      exact ⟨hwk, hbad.1, hbad.2.1, hbad.2.2⟩
    apply hnotA
    refine Punctures.equal_coverage hout 1 hδ0 h8A ?_
    rw [Filter.frequently_atTop]
    intro N
    have hperN : ∀ᶠ k in atTop, N ≤ period (U k) := hper.eventually_ge_atTop N
    obtain ⟨k, ⟨hwk, hrk, hdk, hdyn⟩, hge⟩ := (hfreq_bad.and_eventually hperN).exists
    have hbunch := (strictInterior_gap_and_bunch hout hε hrk hwk hdk).2
    exact ⟨period (U k), hge, U k, le_rfl, hbunch, hdyn⟩
  filter_upwards [hper1, hdyn_ev] with k hp1 hdynk hrk hdk x hx hph
  have halt := Contacts.phase_alternative hout hK hx hph
  rcases halt with ⟨_, hle⟩ | hcomp
  · exfalso
    have hlt := hdynk hrk hdk
    rw [Nat.sub_add_cancel hp1] at hle
    linarith
  · exact hcomp

/-- Original Theorem 1b (Cell 1 — ALL of `MacroscopicWindowPeer` `ContactResolution.signal` +
`ContactCoverage.failure` Price Blowup): At every active macroscopic window `(U k, r k)`,
`LocalSize.Signal c (period (U k) - 1) (8 * r k)` fires and `LocalSize.price c (period (U k)) (16 * r k)`
blows up unconditionally for every `B ≥ 1`. -/
public theorem macroscopicWindowPeer_signal_price_blowup_lock
    {c : ℂ} (hrem : c ∈ remainingBoundary) (hnotA : ¬Ample c)
    (hmac : MacroscopicWindowPeer c) :
    MacroscopicWindowSignalPriceBlowupLock c := by
  have hout : c ∉ attracting := (frontier_subset hrem.1).2
  obtain ⟨U, r, hwin, hr0, hper, hfreq⟩ := hmac
  have hper1 : ∀ᶠ k in atTop, 1 ≤ period (U k) := hper.eventually_ge_atTop 1
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hper (N + 1)
    exact ⟨K, fun k hk => by have := hK k hk; omega⟩
  have hsig : ∀ k : ℕ, 0 < r k → dist c (central (U k)).val < 4 * r k →
      LocalSize.Signal c (period (U k) - 1) (8 * r k) := by
    intro k _ hdk
    exact LocalSize.signal (LocalSize.no_zero hout _) (central_hit (U k)).hit (by linarith)
  refine ⟨U, r, hwin, hr0, hper, hfreq, hsig, ?_⟩
  intro B hB
  have hfail := hper_sub.eventually (LocalSize.failure hout hnotA hB)
  filter_upwards [hper1, hfail] with k hp1 hfk hrk hdk
  have hpass : LocalSize.passes c (period (U k) - 1) (8 * r k) :=
    (LocalSize.passes_iff (LocalSize.no_zero hout _) _).mpr (hsig k hrk hdk)
  have hpr := hfk (8 * r k) (by positivity) hpass
  have h16 : 2 * (8 * r k) = 16 * r k := by ring
  simpa [Nat.sub_add_cancel hp1, h16] using hpr

/-- Bundled Pass 174 Cells 4–5 (`Periods.hidden`) `ContactBranch.zero` fixed-point exclusion on
`ball c R₀` + `SurgeryShieldUniform.extension` uniform response bound on `ball c (Rigidity.safe R₀)` +
`ContactCount.ratio_hits` uniform `FewHits` lock for disjoint pullbacks. -/
@[expose] public def HiddenNoFixedPullShieldExtensionLock (c : ℂ) : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧
    (∀ k : ℕ, Schottky.clear c R₀ k) ∧
    (∀ {n : ℕ} {g : ℂ → ℂ}, Pull c R₀ n g → ∀ x ∈ ball c R₀, g x ≠ x) ∧
    (∀ {y w : ℂ} {i m q : ℕ} {C L : ℝ}, 0 < i → 1 ≤ C → 1 ≤ L →
      Surgery.Shield.Witness c y w i m q C L →
      ∃ j ≤ q, ∃ f : ℂ → ℂ, Schottky.Pull c R₀ j f ∧
        AnalyticOnNhd ℂ (Surgery.Shield.response i m f) (ball c R₀) ∧
        (∀ x ∈ ball c R₀, Surgery.Shield.response i m f x ≠ 0) ∧
        ∀ x ∈ ball c (Rigidity.safe R₀), ‖Surgery.Shield.response i m f x‖ ≤ Surgery.Shield.price C L) ∧
    (∃ q : ℕ, ∀ {i n : ℕ} {g Y : ℂ → ℂ}, i ≤ n → Pull c R₀ i g → Pull c R₀ n Y →
      (∀ z ∈ ball c R₀, Y z ≠ g z) →
      Contacts.FewHits (Graphs.relative id g Y) c (R₀ / 2) (q + q))

/-- Original Theorem 2 (Cells 4–5 `Periods.hidden` — Fixed-Point Exclusion, `SurgeryShieldUniform.extension`,
and `ContactCount.ratio_hits`): On `Periods.hidden`, no holomorphic pullback `Pull c R₀ n g` can have
a fixed point anywhere in `ball c R₀` (via `ContactBranch.zero`), every `Shield.Witness` extends
with uniform upper bound `Shield.price C L` on `ball c (Rigidity.safe R₀)`, and disjoint pullbacks have
uniformly bounded `FewHits` on `ball c (R₀ / 2)`. -/
public theorem hidden_no_fixed_pull_shield_extension_lock
    {c : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀) (hcl : ∀ k : ℕ, Schottky.clear c R₀ k) :
    HiddenNoFixedPullShieldExtensionLock c := by
  refine ⟨R₀, hR₀, hcl, ?_, ?_, ?_⟩
  · intro n g hpull x hx hfix
    exact hcl (n + 1) x hx n (Nat.lt_succ_self n) (Contacts.zero hpull hx hfix)
  · intro y w i m q C L hi hC hL hwit
    exact Surgery.Shield.extension hR₀ (hcl (i + m + q)) hi le_rfl hwit hC hL
  · obtain ⟨q, hcap⟩ := Contacts.capacity 1 Contacts.width_pos
    refine ⟨q, fun {i n g Y} hin hg hY hne => ?_⟩
    exact Contacts.ratio_hits hcap (by positivity : 0 < R₀ / 2) (by linarith) (by linarith)
      (hcl n) hin hg hY hne

/-- Bundled Pass 174 universal `SurgeryHorizonCoverage.alternative`/`obstruction` +
`SurgeryShieldPeriod.absolute` (`218 * period G`) + `SurgeryDepthPeriod.absolute` (`376 * period G`) +
`ContactResolution.signal`/`price` + `ContactPaths.contact_period` lock on all 5 open cells. -/
@[expose] public def HorizonShieldAbsoluteResolutionLock (c : ℂ) : Prop :=
  (∃ C : ℝ, 1 ≤ C ∧
    (∃ᶠ n : ℕ in atTop, Visits.Low c C n ∧ ∃ H : ↑components, Cluster.Nearest c n H) ∧
    ∀ A : ℝ, 1 ≤ A → ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
      ∀ H : ↑components, Cluster.Nearest c n H →
        A * Surgery.Crowd.times n H <
          Surgery.Crowd.total c n (dist c (central H).val)
            (Circuit.near c n (2 * Surgery.Horizon.radius c C n H)) ∨
        ∃ V : ↑components, dist c (central V).val ≤ 200000001 * Surgery.Horizon.radius c C n H ∧
          A * (period V : ℝ) < period H) ∧
  (∀ (G : ↑components) (z : ℂ) (r : ℝ), 0 < r → ‖z‖ < 1 → dist (Dirichlet.g G z) c ≤ r →
    (∃ H : ↑components,
      Surgery.Horizon.First c (500 * (1 + Real.log (1 - Real.log (1 - ‖z‖))) * r) H ∧
      (period H : ℝ) * (1 - ‖z‖) ≤ 218 * period G) ∧
    (∃ H : ↑components,
      Surgery.Horizon.First c (5000 * (1 - Real.log (1 - ‖z‖)) * r) H ∧
      (period H : ℝ) * (1 - ‖z‖) ≤ 376 * period G)) ∧
  (∀ B : ℝ, 1 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ a : ℂ, critical n a = 0 →
    LocalSize.Signal c n (2 * dist c a) ∧ B < LocalSize.price c (n + 1) (4 * dist c a)) ∧
  (∀ {q i : ℕ} {U V : Set ℂ} {x : ℂ}, Level c q U V → 0 < i → i < q →
    x ∈ filled ((quad c)^[q]) U → x ∈ tile c q U i → (quad c)^[i] x = x)

/-- Original Theorem 3 (All 5 Open Cells — Universal `SurgeryHorizonCoverage`,
`SurgeryShieldPeriod.absolute`, `SurgeryDepthPeriod.absolute`, `ContactResolution`, and
`ContactPaths.contact_period` Lock). -/
public theorem not_ample_horizon_shield_absolute_resolution_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hout : c ∉ attracting) (hnotA : ¬Ample c) :
    HorizonShieldAbsoluteResolutionLock c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC, halt⟩ := Surgery.Horizon.alternative
    obtain ⟨hfreq, hor⟩ := halt c hinf
    exact ⟨C, hC, hfreq, hor.resolve_left hnotA⟩
  · intro G z r hr hz hdist
    exact ⟨Surgery.Shield.absolute hout hr hz hdist, Surgery.Depth.absolute hout hr hz hdist⟩
  · intro B hB
    filter_upwards [LocalSize.failure hout hnotA hB] with n hfail a hcrit
    have hnz : critical n c ≠ 0 := LocalSize.no_zero hout n
    have hne : c ≠ a := fun heq => hnz (heq ▸ hcrit)
    have hd : 0 < dist c a := dist_pos.mpr hne
    have hsig : LocalSize.Signal c n (2 * dist c a) := LocalSize.signal hnz hcrit (by linarith)
    have hpass : LocalSize.passes c n (2 * dist c a) := (LocalSize.passes_iff hnz _).mpr hsig
    have hpr := hfail (2 * dist c a) (by positivity) hpass
    have h4 : 2 * (2 * dist c a) = 4 * dist c a := by ring
    exact ⟨hsig, h4 ▸ hpr⟩
  · intro q i U V x hlev hi hiq hx htile
    exact Envelope.contact_period hlev hi hiq hx htile

/-- Original Theorem 4 (Upgraded Exact 5-Cell Equivalence):
Upgrades Pass 173's `volume_infiniteReturns_eq_zero_iff_fivefold_contact_coverage_flow_period_readout_cells`
with `StrictInteriorPhaseCompanionLock` + `MacroscopicWindowSignalPriceBlowupLock` (Cell 1),
`HiddenNoFixedPullShieldExtensionLock` (Cells 4–5), and `HorizonShieldAbsoluteResolutionLock` (all 5 cells). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_horizon_shield_phase_signal_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c ∧ StrictInteriorUnshieldedProductLeapLock c ∧
            StrictInteriorShiftedYoungerLock c ∧ StrictInteriorSamePeriodLeapScanLock c ∧
            StrictInteriorEqualMinimumCenterBlowupLock c ∧
            StrictInteriorSphereSpikeNotCrowdRegionLock c ∧
            StrictInteriorPhaseCompanionLock c) ∨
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
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c ∧
        BoundaryTubeWallsLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        BoundaryAllWallsLock c ∧
        TerminalTraceConstantGapLock c ∧
        BoundaryWallCorePassageChartLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        MacroscopicWindowOuterSphereSpikeLock c ∧
        BoundaryFlowPeriodDecayReverseLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        MacroscopicWindowSignalPriceBlowupLock c ∧
        HorizonShieldAbsoluteResolutionLock c} = 0 ∧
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
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c ∧
        BoundaryTubeWallsLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        BoundaryAllWallsLock c ∧
        TerminalTraceConstantGapLock c ∧
        BoundaryWallCorePassageChartLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        BoundaryFlowPeriodDecayReverseLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        HorizonShieldAbsoluteResolutionLock c} = 0 ∧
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
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c ∧
        BoundaryTubeWallsLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        BoundaryAllWallsLock c ∧
        TerminalTraceConstantGapLock c ∧
        BoundaryWallCorePassageChartLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        BoundaryFlowPeriodDecayReverseLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        HorizonShieldAbsoluteResolutionLock c} = 0 ∧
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
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c ∧
        HiddenFixedDiskBarrierTransportLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        HiddenFixedDiskBarrierEqualInverseLock c ∧
        TerminalTraceConstantGapLock c ∧
        HiddenBarrierSizeMoveContactDeepLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        HiddenContactLocationLowerReadoutLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        HiddenNoFixedPullShieldExtensionLock c ∧
        HorizonShieldAbsoluteResolutionLock c} = 0 ∧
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
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c ∧
        HiddenFixedDiskBarrierTransportLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        HiddenFixedDiskBarrierEqualInverseLock c ∧
        TerminalTraceConstantGapLock c ∧
        HiddenBarrierSizeMoveContactDeepLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        HiddenContactLocationLowerReadoutLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        HiddenNoFixedPullShieldExtensionLock c ∧
        HorizonShieldAbsoluteResolutionLock c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_contact_coverage_flow_period_readout_cells]
  have h1 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c ∧ StrictInteriorUnshieldedProductLeapLock c ∧
            StrictInteriorShiftedYoungerLock c ∧ StrictInteriorSamePeriodLeapScanLock c ∧
            StrictInteriorEqualMinimumCenterBlowupLock c ∧
            StrictInteriorSphereSpikeNotCrowdRegionLock c) ∨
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
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c ∧
        BoundaryTubeWallsLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        BoundaryAllWallsLock c ∧
        TerminalTraceConstantGapLock c ∧
        BoundaryWallCorePassageChartLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        MacroscopicWindowOuterSphereSpikeLock c ∧
        BoundaryFlowPeriodDecayReverseLock c ∧
        ContactCoverageEscapeSignalLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c ∧ StrictInteriorUnshieldedProductLeapLock c ∧
            StrictInteriorShiftedYoungerLock c ∧ StrictInteriorSamePeriodLeapScanLock c ∧
            StrictInteriorEqualMinimumCenterBlowupLock c ∧
            StrictInteriorSphereSpikeNotCrowdRegionLock c ∧
            StrictInteriorPhaseCompanionLock c) ∨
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
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c ∧
        BoundaryTubeWallsLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        BoundaryAllWallsLock c ∧
        TerminalTraceConstantGapLock c ∧
        BoundaryWallCorePassageChartLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        MacroscopicWindowOuterSphereSpikeLock c ∧
        BoundaryFlowPeriodDecayReverseLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        MacroscopicWindowSignalPriceBlowupLock c ∧
        HorizonShieldAbsoluteResolutionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfs, hmac, hsub, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs⟩
      have hout : c ∉ attracting := (frontier_subset hrem.1).2
      exact ⟨hinf, hrem, hfs, hmac, hsub.elim (fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => Or.inl ⟨h1, h2, h3, h4, h5, h6, h7, h8, strictInteriorMacroscopicWindowPeer_phase_companion_lock hrem hnotA h1⟩) Or.inr, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, macroscopicWindowPeer_signal_price_blowup_lock hrem hnotA hmac, not_ample_horizon_shield_absolute_resolution_lock hinf hout hnotA⟩
    · rintro ⟨hinf, hrem, hfs, hmac, hsub, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, _, _⟩
      exact ⟨hinf, hrem, hfs, hmac, hsub.elim (fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => Or.inl ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩) Or.inr, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs⟩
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
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c ∧
        BoundaryTubeWallsLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        BoundaryAllWallsLock c ∧
        TerminalTraceConstantGapLock c ∧
        BoundaryWallCorePassageChartLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        BoundaryFlowPeriodDecayReverseLock c ∧
        ContactCoverageEscapeSignalLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c ∧
        BoundaryTubeWallsLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        BoundaryAllWallsLock c ∧
        TerminalTraceConstantGapLock c ∧
        BoundaryWallCorePassageChartLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        BoundaryFlowPeriodDecayReverseLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        HorizonShieldAbsoluteResolutionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs⟩
      have hout : c ∉ attracting := (frontier_subset hrem.1).2
      exact ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, not_ample_horizon_shield_absolute_resolution_lock hinf hout hnotA⟩
    · rintro ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, _⟩
      exact ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs⟩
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
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c ∧
        BoundaryTubeWallsLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        BoundaryAllWallsLock c ∧
        TerminalTraceConstantGapLock c ∧
        BoundaryWallCorePassageChartLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        BoundaryFlowPeriodDecayReverseLock c ∧
        ContactCoverageEscapeSignalLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c ∧
        BoundaryTubeWallsLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        BoundaryAllWallsLock c ∧
        TerminalTraceConstantGapLock c ∧
        BoundaryWallCorePassageChartLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        BoundaryFlowPeriodDecayReverseLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        HorizonShieldAbsoluteResolutionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs⟩
      have hout : c ∉ attracting := (frontier_subset hrem.1).2
      exact ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, not_ample_horizon_shield_absolute_resolution_lock hinf hout hnotA⟩
    · rintro ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs⟩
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
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c ∧
        HiddenFixedDiskBarrierTransportLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        HiddenFixedDiskBarrierEqualInverseLock c ∧
        TerminalTraceConstantGapLock c ∧
        HiddenBarrierSizeMoveContactDeepLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        HiddenContactLocationLowerReadoutLock c ∧
        ContactCoverageEscapeSignalLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c ∧
        HiddenFixedDiskBarrierTransportLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        HiddenFixedDiskBarrierEqualInverseLock c ∧
        TerminalTraceConstantGapLock c ∧
        HiddenBarrierSizeMoveContactDeepLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        HiddenContactLocationLowerReadoutLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        HiddenNoFixedPullShieldExtensionLock c ∧
        HorizonShieldAbsoluteResolutionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, ⟨R₀, hR₀, hcl⟩, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs⟩
      have hout : c ∉ attracting := hinf.exceptional_mem.2
      exact ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, ⟨R₀, hR₀, hcl⟩, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hidden_no_fixed_pull_shield_extension_lock hR₀ hcl, not_ample_horizon_shield_absolute_resolution_lock hinf hout hnotA⟩
    · rintro ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, _, _⟩
      exact ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs⟩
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
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c ∧
        HiddenFixedDiskBarrierTransportLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        HiddenFixedDiskBarrierEqualInverseLock c ∧
        TerminalTraceConstantGapLock c ∧
        HiddenBarrierSizeMoveContactDeepLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        HiddenContactLocationLowerReadoutLock c ∧
        ContactCoverageEscapeSignalLock c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c ∧
        HiddenFixedDiskBarrierTransportLock c ∧
        ShiftedSparseSignedFoldYoungerLock c ∧
        HiddenFixedDiskBarrierEqualInverseLock c ∧
        TerminalTraceConstantGapLock c ∧
        HiddenBarrierSizeMoveContactDeepLock c ∧
        BarrierContactRemainderCostClearRootLock c ∧
        HiddenContactLocationLowerReadoutLock c ∧
        ContactCoverageEscapeSignalLock c ∧
        HiddenNoFixedPullShieldExtensionLock c ∧
        HorizonShieldAbsoluteResolutionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, ⟨R₀, hR₀, hcl⟩, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs⟩
      have hout : c ∉ attracting := hinf.exceptional_mem.2
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, ⟨R₀, hR₀, hcl⟩, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hidden_no_fixed_pull_shield_extension_lock hR₀ hcl, not_ample_horizon_shield_absolute_resolution_lock hinf hout hnotA⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, _, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs⟩
  rw [h1, h2, h3, h4, h5]

end
end MandelbrotArea.QuadTransferKoebeHorizonShieldPhaseSignalBridge
