module

public import MandelbrotArea.QuadTransferKoebeMissedReturnsCoreWindowRingsBridge
public import MandelbrotArea.PerturbTest
public import MandelbrotArea.PerturbCriterion
public import MandelbrotArea.DistortionSurgery
public import MandelbrotArea.SatelliteBudget
public import MandelbrotArea.CriticalRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pass 177: Cell 1 PerturbTest.pass_limit Radial-Sum Convergence + Universal DistortionSurgery,
SatelliteBudget, CriticalRank, and PerturbCriterion Top-Level Leaf Lock

Building directly on Pass 176 (QuadTransferKoebeMissedReturnsCoreWindowRingsBridge.lean, db3d645),
this module bridges five remaining unbridged complex-plane top-level prebuilt leaves:
PerturbTest, PerturbCriterion, DistortionSurgery, SatelliteBudget, and CriticalRank.
-/

namespace MandelbrotArea.QuadTransferKoebePerturbLimitDistortionSatelliteRankBridge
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
open MandelbrotArea.QuadTransferKoebeHorizonShieldPhaseSignalBridge
open MandelbrotArea.QuadTransferKoebeDoubleChargeTransportOscillationBridge
open MandelbrotArea.QuadTransferKoebeMissedReturnsCoreWindowRingsBridge

/-- Bundled Pass 177 Cell 1 (`StrictInteriorMacroscopicWindowPeer`) `PerturbTest.pass_limit`
lock: along a strictly increasing subsequence of strict-interior macroscopic windows
(`Punctures.Shape.Window (U m) (r m)`), `r m * jac (U m) → ∞`, forcing the rescaled
multi-period area sum `-2 * ∑' k, Perturbation.picked (U m) k` to converge unconditionally
to the universal radial sum `∑' w : Perturbation.UnitPoint, scaledRadial w.val`. -/
@[expose] public def StrictInteriorPerturbRadialLimitLock (c : ℂ) : Prop :=
  ∃ (ε : ℝ), 0 < ε ∧
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ m in atTop, Punctures.Shape.Window (U m) (r m)) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun m => period (U m)) atTop atTop ∧
      (∀ m : ℕ, 0 < r m ∧ dist c (central (U m)).val ≤ (4 / (1 + ε)) * r m) ∧
      Tendsto (fun m => r m * jac (U m)) atTop atTop ∧
      Tendsto (fun m => (-2 : ℂ) * (↑(∑' k, Perturbation.picked (U m) k) : ℂ))
        atTop (𝓝 (∑' w : Perturbation.UnitPoint, scaledRadial w.val))

/-- Original Theorem 1 (Cell 1 — `StrictInteriorMacroscopicWindowPeer` `PerturbTest.pass_limit`
Convergence): Extracts the strict-interior subsequence where `r (φ m) * jac (U (φ m)) → ∞`
from Pass 171's `dist c (central (U k)) * jac (U k)` blowup and applies `Perturbation.pass_limit`. -/
public theorem strictInteriorMacroscopicWindowPeer_perturb_radial_limit_lock
    {c : ℂ} (hrem : c ∈ remainingBoundary) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    StrictInteriorPerturbRadialLimitLock c := by
  obtain ⟨ε, hε, U, r, hwin, hr0, hper, hfreq, _, hjac_ev, _⟩ :=
    strictInteriorMacroscopicWindowPeer_samePeriod_leap_scan_and_jac_blowup_lock hrem hnotA hsi
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hdiv4 : 4 / (1 + ε) < 4 := by
    rw [div_lt_iff₀ h1ε]
    linarith
  obtain ⟨φ, hφ_mono, hφ_prop⟩ :=
    Filter.extraction_of_frequently_atTop hfreq
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hwin' : ∀ᶠ m in atTop, Punctures.Shape.Window (U (φ m)) (r (φ m)) :=
    hφ_top.eventually hwin
  have hr0' : Tendsto (r ∘ φ) atTop (𝓝 0) := hr0.comp hφ_top
  have hper' : Tendsto (fun m => period (U (φ m))) atTop atTop := hper.comp hφ_top
  have hrjac : Tendsto (fun m => r (φ m) * jac (U (φ m))) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let A : ℝ := max 1 (4 * B)
    have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [hφ_top.eventually (hjac_ev A hA)] with m hm
    obtain ⟨hrm, hdm⟩ := hφ_prop m
    have hlt : A < dist c (central (U (φ m))).val * jac (U (φ m)) := hm
    have hjpos : 0 < jac (U (φ m)) := by
      by_contra hjle
      push Not at hjle
      have hprod : dist c (central (U (φ m))).val * jac (U (φ m)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos dist_nonneg hjle
      linarith
    have hdle : dist c (central (U (φ m))).val ≤ 4 * r (φ m) :=
      hdm.trans (mul_le_mul_of_nonneg_right hdiv4.le hrm.le)
    have hmul : dist c (central (U (φ m))).val * jac (U (φ m)) ≤ 4 * (r (φ m) * jac (U (φ m))) := by
      nlinarith
    have h4B : 4 * B ≤ A := le_max_right _ _
    linarith
  exact ⟨ε, hε, U ∘ φ, r ∘ φ, hwin', hr0', hper', hφ_prop, hrjac,
    Perturbation.pass_limit hwin' hrjac⟩

/-- Bundled Pass 177 universal top-level leaf lock on all 5 open cells:
1. `DistortionSurgery.obstruction`: unrealized low-cost dynamical packing runs at every scale.
2. `SatelliteBudget` (`NeutralCycle.Chain.speed_coverage` & `Chain.mixed` contrapositives):
   superexponential speed-Jacobian growth and shrinking-radius/budget failure along any
   hyperbolic-component chain landing at `c`.
3. `CriticalRank.rank` & `CriticalRank.two_sided`: nonempty finite return clusters with
   two-sided derivative bounds for every `θ > 1`.
4. `PerturbCriterion.large_iff`: `Perturbation.LargeTargets c ↔ Perturbation.ArbitrarilyDeep c`. -/
@[expose] public def DistortionSatelliteRankPerturbLock (c : ℂ) : Prop :=
  (∀ {τ C L r B A δ : ℝ} (m : ℕ),
    Surgery.Available τ C → Carve.limit C ≤ L → 0 < r → r ≤ 1 → 0 ≤ B → 0 ≤ A → 0 < δ →
    ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ p : Surgery.Run c R τ L,
      m ≤ p.i ∧ (∀ j ∈ p.cuts.indices, m ≤ j) ∧ p.cuts.cost c R τ ≤ 512 * (C + 1048576) ∧
      ∀ V : ↑components, p.i ≤ period V → ¬p.realized V r B A) ∧
  (∀ {W : ℕ → ↑components} {ρ : ℕ → ℝ} {n : ℕ → ℕ} {K : ℝ},
    NeutralCycle.Chain W ρ → NeutralCycle.Lands W c → Function.Injective n → 0 < K →
    (∃ j : ℕ, Real.exp (K * ((j : ℝ) + 1)) <
      NeutralCycle.speed (W (n j + 1)) 1 * jac (W (n j + 1))) ∧
    (∃ j : ℕ, ρ (n j + 1) < Real.exp (-(K * ((j : ℝ) + 1))) ∧
      ¬NeutralCycle.Budget (W (n j + 1)) (Real.exp (-(K * ((j : ℝ) + 1)))))) ∧
  (∀ {θ : ℝ}, 1 < θ →
    (∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {r : ℝ}, r ≤ 1 → ‖dyn c (n + 1)‖ ≤ r →
      ∃ I : Finset ℕ, I ⊆ Visits.cluster c n r ∧ I.Nonempty ∧
        ∀ i ∈ I, r ≤ K * (I.card : ℝ) ^ θ * ‖dyn c (i + 1)‖) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ →
      ∃ n : ℕ, ‖critical n c‖ < δ ∧ ∃ I : Finset ℕ, I.Nonempty ∧
        ∀ i ∈ I, i ≤ n ∧ dist (critical i c) (critical n c) ≤ ‖critical n c‖ / 4 ∧
          ‖dyn c (i + 1)‖ ≤ K ∧ 1 ≤ K * (I.card : ℝ) ^ θ * ‖dyn c (i + 1)‖)) ∧
  (Perturbation.LargeTargets c ↔ Perturbation.ArbitrarilyDeep c)

/-- Original Theorem 2 (All 5 Open Cells — Universal `DistortionSurgery`, `SatelliteBudget`,
`CriticalRank`, and `PerturbCriterion` Lock). -/
public theorem not_ample_distortion_satellite_rank_perturb_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c) :
    DistortionSatelliteRankPerturbLock c := by
  refine ⟨?_, ?_, ?_, Perturbation.large_iff⟩
  · intro τ C L r B A δ m hav hL hr hr1 hB hA hδ
    exact Distortion.obstruction hav hinf hnotA hL hr hr1 hB hA hδ m
  · intro W ρ n K hch hland hinj hK
    constructor
    · by_contra hnot
      push Not at hnot
      exact hnotA (NeutralCycle.Chain.speed_coverage hch hland hinj hK hnot)
    · by_contra hnot
      push Not at hnot
      apply hnotA
      refine NeutralCycle.Chain.mixed hch hland hinj hK fun j => ?_
      by_cases hρ : Real.exp (-(K * ((j : ℝ) + 1))) ≤ ρ (n j + 1)
      · exact Or.inl hρ
      · push Not at hρ
        exact Or.inr (hnot j hρ)
  · intro θ hθ
    obtain ⟨K₁, hK₁, hrk⟩ := Visits.rank hθ
    obtain ⟨K₂, hK₂, hts⟩ := Visits.two_sided hθ
    exact ⟨⟨K₁, hK₁, fun {n r} hr hdyn => hrk hinf hr hdyn⟩,
           ⟨K₂, hK₂, fun δ hδ => hts hinf δ hδ⟩⟩

/-- Original Theorem 3 (Upgraded Exact 5-Cell Equivalence):
Upgrades Pass 176's `volume_infiniteReturns_eq_zero_iff_fivefold_missed_returns_core_window_rings_cells`
with `StrictInteriorPerturbRadialLimitLock` (Cell 1 strict-interior) and
`DistortionSatelliteRankPerturbLock` (all 5 open cells). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_perturb_limit_distortion_satellite_rank_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c ∧ StrictInteriorUnshieldedProductLeapLock c ∧
            StrictInteriorShiftedYoungerLock c ∧ StrictInteriorSamePeriodLeapScanLock c ∧
            StrictInteriorEqualMinimumCenterBlowupLock c ∧
            StrictInteriorSphereSpikeNotCrowdRegionLock c ∧
            StrictInteriorPhaseCompanionLock c ∧
            StrictInteriorInnerPriceTouchLock c ∧
            StrictInteriorPerturbRadialLimitLock c) ∨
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
        HorizonShieldAbsoluteResolutionLock c ∧
        MacroscopicWindowPriceOscillationCirclesLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} = 0 ∧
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
        HorizonShieldAbsoluteResolutionLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} = 0 ∧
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
        HorizonShieldAbsoluteResolutionLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} = 0 ∧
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
        HorizonShieldAbsoluteResolutionLock c ∧
        HiddenHorizonShieldTransportLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        HiddenFatouCoreControlledLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} = 0 ∧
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
        HorizonShieldAbsoluteResolutionLock c ∧
        HiddenHorizonShieldTransportLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        HiddenFatouCoreControlledLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_missed_returns_core_window_rings_cells]
  have h1 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c ∧ StrictInteriorUnshieldedProductLeapLock c ∧
            StrictInteriorShiftedYoungerLock c ∧ StrictInteriorSamePeriodLeapScanLock c ∧
            StrictInteriorEqualMinimumCenterBlowupLock c ∧
            StrictInteriorSphereSpikeNotCrowdRegionLock c ∧
            StrictInteriorPhaseCompanionLock c ∧
            StrictInteriorInnerPriceTouchLock c) ∨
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
        HorizonShieldAbsoluteResolutionLock c ∧
        MacroscopicWindowPriceOscillationCirclesLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c ∧ StrictInteriorUnshieldedProductLeapLock c ∧
            StrictInteriorShiftedYoungerLock c ∧ StrictInteriorSamePeriodLeapScanLock c ∧
            StrictInteriorEqualMinimumCenterBlowupLock c ∧
            StrictInteriorSphereSpikeNotCrowdRegionLock c ∧
            StrictInteriorPhaseCompanionLock c ∧
            StrictInteriorInnerPriceTouchLock c ∧
            StrictInteriorPerturbRadialLimitLock c) ∨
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
        HorizonShieldAbsoluteResolutionLock c ∧
        MacroscopicWindowPriceOscillationCirclesLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfs, hmac, hsub, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, hspb, hhsar, hmpo, hdcl, hber, hmr⟩
      refine ⟨hinf, hrem, hfs, hmac, ?_, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, hspb, hhsar, hmpo, hdcl, hber, hmr,
        not_ample_distortion_satellite_rank_perturb_lock hinf hnotA⟩
      rcases hsub with ⟨hsi, htw, hbd, hup, hsy, hsp, hem, hss, hpc, hipt⟩ | hbh
      · exact Or.inl ⟨hsi, htw, hbd, hup, hsy, hsp, hem, hss, hpc, hipt,
          strictInteriorMacroscopicWindowPeer_perturb_radial_limit_lock hrem hnotA hsi⟩
      · exact Or.inr hbh
    · rintro ⟨hinf, hrem, hfs, hmac, hsub, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, hspb, hhsar, hmpo, hdcl, hber, hmr, _⟩
      refine ⟨hinf, hrem, hfs, hmac, ?_, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, hspb, hhsar, hmpo, hdcl, hber, hmr⟩
      rcases hsub with ⟨hsi, htw, hbd, hup, hsy, hsp, hem, hss, hpc, hipt, _⟩ | hbh
      · exact Or.inl ⟨hsi, htw, hbd, hup, hsy, hsp, hem, hss, hpc, hipt⟩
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
        HorizonShieldAbsoluteResolutionLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        HorizonShieldAbsoluteResolutionLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr⟩
      exact ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, not_ample_distortion_satellite_rank_perturb_lock hinf hnotA⟩
    · rintro ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, _⟩
      exact ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr⟩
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
        ContactCoverageEscapeSignalLock c ∧
        HorizonShieldAbsoluteResolutionLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        HorizonShieldAbsoluteResolutionLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr⟩
      exact ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, not_ample_distortion_satellite_rank_perturb_lock hinf hnotA⟩
    · rintro ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr⟩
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
        ContactCoverageEscapeSignalLock c ∧
        HiddenNoFixedPullShieldExtensionLock c ∧
        HorizonShieldAbsoluteResolutionLock c ∧
        HiddenHorizonShieldTransportLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        HiddenFatouCoreControlledLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        HorizonShieldAbsoluteResolutionLock c ∧
        HiddenHorizonShieldTransportLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        HiddenFatouCoreControlledLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr⟩
      exact ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, not_ample_distortion_satellite_rank_perturb_lock hinf hnotA⟩
    · rintro ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, _⟩
      exact ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr⟩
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
        ContactCoverageEscapeSignalLock c ∧
        HiddenNoFixedPullShieldExtensionLock c ∧
        HorizonShieldAbsoluteResolutionLock c ∧
        HiddenHorizonShieldTransportLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        HiddenFatouCoreControlledLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c} = {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        HorizonShieldAbsoluteResolutionLock c ∧
        HiddenHorizonShieldTransportLock c ∧
        DoubleChargeLocationLocalReadLock c ∧
        HiddenFatouCoreControlledLock c ∧
        BackwardEscapeRingsSingleSplitLock c ∧
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, not_ample_distortion_satellite_rank_perturb_lock hinf hnotA⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr⟩
  rw [h1, h2, h3, h4, h5]

end
end MandelbrotArea.QuadTransferKoebePerturbLimitDistortionSatelliteRankBridge
