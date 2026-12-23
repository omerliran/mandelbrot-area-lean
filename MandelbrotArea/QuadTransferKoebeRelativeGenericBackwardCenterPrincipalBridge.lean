module

public import MandelbrotArea.QuadTransferKoebePerturbLimitDistortionSatelliteRankBridge
public import MandelbrotArea.RelativeGeneric
public import MandelbrotArea.BackwardFailures
public import MandelbrotArea.CenterRecurrence
public import MandelbrotArea.PrincipalNestCascade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pass 178: Cell 4 PerturbTest.pass_limit + Cell 1/4 CenterRecurrence Motion Rigidity +
RelativeGeneric Residual Ample Genericity + BackwardFailures Transfer +
PrincipalNestCascade Aspect-Ratio Zero-Area Lock

Building directly on Pass 177
(`QuadTransferKoebePerturbLimitDistortionSatelliteRankBridge.lean`, `de1468f`),
this module bridges four remaining complex-plane top-level prebuilt leaves
(`RelativeGeneric`, `BackwardFailures`, `CenterRecurrence`, `PrincipalNestCascade`)
and extends Pass 177's `PerturbTest.pass_limit` radial-sum convergence to Cell 4
(`HasFixedScalePeer` on `Periods.hidden`).
-/

namespace MandelbrotArea.QuadTransferKoebeRelativeGenericBackwardCenterPrincipalBridge
noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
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
open MandelbrotArea.QuadTransferKoebePerturbLimitDistortionSatelliteRankBridge

/-- Helper: every hyperbolic component of period `≥ 2` has nonzero center. -/
private lemma central_ne_zero_of_two_le_period {U : ↑components} (hp : 2 ≤ period U) :
    (central U).val ≠ 0 := by
  have h0 : critical 0 (central U).val ≠ 0 := (central_hit U).earlier 0 (by omega)
  simpa [critical] using h0

/-- Bundled Pass 178 Cell 4 (`HasFixedScalePeer` on `Periods.hidden`) `PerturbTest.pass_limit`
and `CenterRecurrence` motion-polynomial rigidity lock on the period-doubling satellites `D k`:
1. The rescaled multi-period area sum `-2 * ∑' j, Perturbation.picked (U k) j` converges to
   `∑' w : Perturbation.UnitPoint, scaledRadial w.val`.
2. Eventually `2 ≤ period (D k)` and `(central (D k)).val ≠ 0`, so
   `CenterMotion.motionPoly (central (D k)).val (period (D k) - 1)` has no roots on the unit
   circle (`CenterMotion.normalized_ne`) and every bounded linearized pullback sequence along
   `D k` decays to `0` (`CenterMotion.decay_motion`). -/
@[expose] public def FixedScalePerturbAndSatelliteMotionLock (c : ℂ) : Prop :=
  ∃ (U D : ℕ → ↑components) (r : ℕ → ℝ),
    (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
    Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
    Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 (Metric.infDist c Mᶜ)) ∧
    Tendsto (fun k => (-2 : ℂ) * (↑(∑' j, Perturbation.picked (U k) j) : ℂ))
      atTop (𝓝 (∑' w : Perturbation.UnitPoint, scaledRadial w.val)) ∧
    (∀ᶠ k in atTop,
      2 ≤ period (D k) ∧
      (central (D k)).val ≠ 0 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        (CenterMotion.motionPoly (central (D k)).val (period (D k) - 1)).eval z ≠ 0) ∧
      (∀ {u : ℕ → ℕ → ℂ},
        (∀ m, u 0 m = 0) →
        (∀ m, u (period (D k) - 1) m = 0) →
        (∃ B : ℝ, ∀ m, ‖u 1 m‖ ≤ B) →
        (∀ i < period (D k) - 1,
          Tendsto (fun m => u (i + 1) m -
            (2 * critical i (central (D k)).val * u i (m + 1) +
              CenterMotion.orbitRatio (central (D k)).val i ^ 2 * u 1 m)) atTop (𝓝 0)) →
        ∀ i ≤ period (D k) - 1, Tendsto (u i) atTop (𝓝 0)))

/-- Original Theorem 1 (Cell 4 — `HasFixedScalePeer` `PerturbTest.pass_limit` +
`CenterRecurrence` Satellite Motion Lock). -/
public theorem hasFixedScalePeer_perturb_and_satellite_motion_lock
    {c : ℂ} (hfs : HasFixedScalePeer c) :
    FixedScalePerturbAndSatelliteMotionLock c := by
  obtain ⟨U, D, r, hwin, hrjac, _, _, _, _, _, hsat, hdist⟩ := hfs
  refine ⟨U, D, r, hwin, hrjac, hdist, Perturbation.pass_limit hwin hrjac, ?_⟩
  filter_upwards [hsat] with k hk
  have hpD : 2 ≤ period (D k) := by
    have hpos : 0 < period (U k) := period_pos (U k)
    omega
  have hne : (central (D k)).val ≠ 0 := central_ne_zero_of_two_le_period hpD
  have hhit : critical (period (D k) - 1) (central (D k)).val = 0 := (central_hit (D k)).hit
  refine ⟨hpD, hne, ?_, ?_⟩
  · intro z hz
    exact CenterMotion.normalized_ne hne hhit z hz
  · intro u hu0 hun hbd hstep i hi
    exact CenterMotion.decay_motion hne hhit hu0 hun hbd hstep hi

/-- Bundled Pass 178 Cell 1 (`MacroscopicWindowPeer`) `CenterRecurrence` motion-polynomial
rigidity lock: along the diverging-period window sequence `U k`, eventually `2 ≤ period (U k)`,
`(central (U k)).val ≠ 0`, `CenterMotion.motionPoly` is unit-circle nonvanishing, and every
bounded linearized pullback sequence along `U k` decays to `0`. -/
@[expose] public def MacroscopicWindowCenterMotionLock (c : ℂ) : Prop :=
  ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
    (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun k => period (U k)) atTop atTop ∧
    (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val < 4 * r k) ∧
    (∀ᶠ k in atTop,
      2 ≤ period (U k) ∧
      (central (U k)).val ≠ 0 ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        (CenterMotion.motionPoly (central (U k)).val (period (U k) - 1)).eval z ≠ 0) ∧
      (∀ {u : ℕ → ℕ → ℂ},
        (∀ m, u 0 m = 0) →
        (∀ m, u (period (U k) - 1) m = 0) →
        (∃ B : ℝ, ∀ m, ‖u 1 m‖ ≤ B) →
        (∀ i < period (U k) - 1,
          Tendsto (fun m => u (i + 1) m -
            (2 * critical i (central (U k)).val * u i (m + 1) +
              CenterMotion.orbitRatio (central (U k)).val i ^ 2 * u 1 m)) atTop (𝓝 0)) →
        ∀ i ≤ period (U k) - 1, Tendsto (u i) atTop (𝓝 0)))

/-- Original Theorem 2 (Cell 1 — `MacroscopicWindowPeer` `CenterRecurrence` Motion Lock). -/
public theorem macroscopicWindowPeer_center_motion_lock
    {c : ℂ} (hrem : c ∈ remainingBoundary) (hnotA : ¬Ample c)
    (hmac : MacroscopicWindowPeer c) :
    MacroscopicWindowCenterMotionLock c := by
  obtain ⟨U, r, hwin, hr0, hper, hfreq, _⟩ :=
    macroscopicWindowPeer_outer_sphere_spike_lock hrem hnotA hmac
  refine ⟨U, r, hwin, hr0, hper, hfreq, ?_⟩
  filter_upwards [hper.eventually_ge_atTop 2] with k hpU
  have hne : (central (U k)).val ≠ 0 := central_ne_zero_of_two_le_period hpU
  have hhit : critical (period (U k) - 1) (central (U k)).val = 0 := (central_hit (U k)).hit
  refine ⟨hpU, hne, ?_, ?_⟩
  · intro z hz
    exact CenterMotion.normalized_ne hne hhit z hz
  · intro u hu0 hun hbd hstep i hi
    exact CenterMotion.decay_motion hne hhit hu0 hun hbd hstep hi

/-- Bundled Pass 178 Cells 1–3 (`remainingBoundary`) `BackwardFailures` transfer lock:
any small backward critical-preimage multiplier at `c ∈ remainingBoundary` forces a
`1 / 57`-Hausdorff-dimension nonempty tower set `Backward.Towers n r`. -/
@[expose] public def RemainingBoundaryBackwardFailureLock (c : ℂ) : Prop :=
  ∀ {n : ℕ} {r : ℝ}, Backward.Small c n r →
    (1 : ℝ≥0∞) / 57 ≤ dimH (Backward.Towers n r) ∧ (Backward.Towers n r).Nonempty

/-- Original Theorem 3 (Cells 1–3 `remainingBoundary` — `BackwardFailures` Transfer Lock). -/
public theorem remainingBoundary_backward_failure_lock
    {c : ℂ} (hrem : c ∈ remainingBoundary) :
    RemainingBoundaryBackwardFailureLock c := by
  intro n r hsmall
  exact ⟨Backward.transfer hrem.1 hsmall, Backward.exists_tower hrem.1 hsmall⟩

/-- Original Theorem 4 (Topological Genericity on `InfiniteReturns ∩ frontier M` via
`RelativeGeneric.generic`): `Ample` holds on a residual (dense `Gδ`) subset of
`{c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ frontier M}`, while its certified dense `Gδ`
subset has Lebesgue measure zero. Also exposes `boundary_levels` and `boundary_primitive`. -/
public theorem relativeGeneric_infiniteReturns_frontier :
    let T : Set ℂ := {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ frontier M}
    IsGδ (Renorm.Landing.repeated T) ∧
    Dense (Renorm.Landing.repeated T) ∧
    (∀ᶠ x : T in _root_.residual T, Ample x.val) ∧
    volume (Subtype.val '' Renorm.Landing.repeated T) = 0 ∧
    (IsGδ (Renorm.Landing.repeated Renorm.Landing.renormalized) ∧
      Dense (Renorm.Landing.repeated Renorm.Landing.renormalized) ∧
      (∀ᶠ x : Renorm.Landing.renormalized in _root_.residual Renorm.Landing.renormalized, Ample x.val) ∧
      volume (Subtype.val '' Renorm.Landing.repeated Renorm.Landing.renormalized) = 0) ∧
    (IsGδ (Renorm.Landing.repeated Renorm.Landing.primitive) ∧
      Dense (Renorm.Landing.repeated Renorm.Landing.primitive) ∧
      (∀ᶠ x : Renorm.Landing.primitive in _root_.residual Renorm.Landing.primitive, Ample x.val) ∧
      volume (Subtype.val '' Renorm.Landing.repeated Renorm.Landing.primitive) = 0) := by
  intro T
  have hgen := Renorm.Landing.generic (T := T)
    (fun x hx => ⟨hx.2.1.unbounded.infinite, hx.1⟩)
    (fun x hx => hx.2)
  exact ⟨hgen.1, hgen.2.1, hgen.2.2.1, hgen.2.2.2,
    Renorm.Landing.boundary_levels, Renorm.Landing.boundary_primitive⟩

/-- Bundled Pass 178 universal top-level leaf lock on all 5 open cells:
1. `PrincipalNestCascade`: under `Julia.Shrinking c` and a uniform scale-invariant aspect ratio
   `lam > 1` on critical-value annuli at non-central returns, both the odd-winding modulus lower
   bound `stdModulus 1 lam / 2` (`half_stdModulus_le_succ_of_cv_aspect_ratio`) and the
   dynamical zero-area conclusion `volume (⋂ k, yoccozPrincipalPiece c angles R d₀ k) = 0`
   (`volume_iInter_yoccozPrincipalPiece_eq_zero_of_cv_aspect_ratio`) hold unconditionally.
2. `CenterRecurrence`: for every hyperbolic component `U` with `2 ≤ period U`,
   `CenterMotion.motionPoly` is unit-circle nonvanishing and bounded pullback sequences decay.
3. `BackwardFailures`: `Backward.boundary_iff`, `Backward.tower_obstruction`, and
   `Backward.unit_false`. -/
@[expose] public def PrincipalNestAspectRatioAndCenterMotionLock (c : ℂ) : Prop :=
  (∀ {angles : Finset ℂ} (_h : Julia.Shrinking c)
      (_hang : ∀ w ∈ angles, ‖w‖ = 1) (_hsq : ∀ w ∈ angles, w ^ 2 ∈ angles)
      {R : ℝ} (_hR : 0 < R) {d₀ : ℕ}
      (_hcut : ∀ k, (0 : ℂ) ∈ Parapuzzle.yoccozCut c angles R
        (Parapuzzle.yoccozPrincipalDepth c angles R d₀ k +
          Parapuzzle.yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
      (_h0 : ∀ k, (0 : ℂ) ∈ Parapuzzle.yoccozPrincipalPiece c angles R d₀ k)
      (_hrec : ∀ k, (0 : ℂ) ∈ Parapuzzle.returnDomain (quad c)
        (Parapuzzle.yoccozPrincipalPiece c angles R d₀ k))
      (_hnc : ∀ N, ∃ k ≥ N,
        ¬Parapuzzle.IsCentralReturn (quad c) (Parapuzzle.equipotentialDomain c R)
          (Parapuzzle.yoccozBarrier c angles R) d₀ 0 k)
      {lam : ℝ} (_hlam : 1 < lam)
      (_haspect : ∀ k,
        ¬Parapuzzle.IsCentralReturn (quad c) (Parapuzzle.equipotentialDomain c R)
          (Parapuzzle.yoccozBarrier c angles R) d₀ 0 k →
        ∃ r > 0,
          Parapuzzle.yoccozCvSubpiece c angles R d₀ k ⊆
            closedBall ((quad c)^[Parapuzzle.yoccozPrincipalReturnTime c angles R d₀ k] 0) r ∧
          ball ((quad c)^[Parapuzzle.yoccozPrincipalReturnTime c angles R d₀ k] 0) (lam * r) ⊆
            Parapuzzle.yoccozPrincipalPiece c angles R d₀ k),
      volume (⋂ k : ℕ, Parapuzzle.yoccozPrincipalPiece c angles R d₀ k) = 0) ∧
  (∀ (U : ↑components), 2 ≤ period U →
    (central U).val ≠ 0 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      (CenterMotion.motionPoly (central U).val (period U - 1)).eval z ≠ 0) ∧
    (∀ {u : ℕ → ℕ → ℂ},
      (∀ m, u 0 m = 0) →
      (∀ m, u (period U - 1) m = 0) →
      (∃ B : ℝ, ∀ m, ‖u 1 m‖ ≤ B) →
      (∀ i < period U - 1,
        Tendsto (fun m => u (i + 1) m -
          (2 * critical i (central U).val * u i (m + 1) +
            CenterMotion.orbitRatio (central U).val i ^ 2 * u 1 m)) atTop (𝓝 0)) →
      ∀ i ≤ period U - 1, Tendsto (u i) atTop (𝓝 0))) ∧
  ((1 : ℝ≥0∞) / 57 ≤ dimH (Backward.Towers 5 (1999 / 2000)) ∧
    (¬∀ (a : ℂ), Renorm.InfiniteReturns a → ∀ z : ℂ, (quad a)^[5] z = 0 → 1 ≤ ‖mulAt a z 5‖) ∧
    (∀ (n : ℕ) (r : ℝ),
      (∀ a ∈ frontier M, ∀ z : ℂ, (quad a)^[n] z = 0 → r ≤ ‖mulAt a z n‖) ↔
      (∀ a ∈ frontier M, PrimitiveInfinite a → Ample a →
        ∀ z : ℂ, (quad a)^[n] z = 0 → r ≤ ‖mulAt a z n‖)))

/-- Original Theorem 5 (All 5 Open Cells — Universal `PrincipalNestCascade`,
`CenterRecurrence`, and `BackwardFailures` Lock). -/
public theorem universal_principalNest_centerMotion_backward_lock (c : ℂ) :
    PrincipalNestAspectRatioAndCenterMotionLock c := by
  refine ⟨?_, ?_, ?_⟩
  · intro angles h hang hsq R hR d₀ hcut h0 hrec hnc lam hlam haspect
    exact Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_cv_aspect_ratio
      h hang hsq hR hcut h0 hrec hnc hlam haspect
  · intro U hpU
    have hne : (central U).val ≠ 0 := central_ne_zero_of_two_le_period hpU
    have hhit : critical (period U - 1) (central U).val = 0 := (central_hit U).hit
    refine ⟨hne, fun z hz => CenterMotion.normalized_ne hne hhit z hz, ?_⟩
    intro u hu0 hun hbd hstep i hi
    exact CenterMotion.decay_motion hne hhit hu0 hun hbd hstep hi
  · exact ⟨Backward.tower_obstruction, Backward.unit_false, fun _ _ => Backward.boundary_iff⟩

/-- Original Theorem 6 (Upgraded Exact 5-Cell Equivalence):
Upgrades Pass 177's `volume_infiniteReturns_eq_zero_iff_fivefold_perturb_limit_distortion_satellite_rank_cells`
with `MacroscopicWindowCenterMotionLock` (Cell 1), `RemainingBoundaryBackwardFailureLock`
(Cells 1–3), `FixedScalePerturbAndSatelliteMotionLock` (Cell 4), and
`PrincipalNestAspectRatioAndCenterMotionLock` (all 5 open cells). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_relative_generic_backward_center_principal_cells :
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
        DistortionSatelliteRankPerturbLock c ∧
        MacroscopicWindowCenterMotionLock c ∧
        RemainingBoundaryBackwardFailureLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} = 0 ∧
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
        DistortionSatelliteRankPerturbLock c ∧
        RemainingBoundaryBackwardFailureLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} = 0 ∧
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
        DistortionSatelliteRankPerturbLock c ∧
        RemainingBoundaryBackwardFailureLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} = 0 ∧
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
        DistortionSatelliteRankPerturbLock c ∧
        FixedScalePerturbAndSatelliteMotionLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} = 0 ∧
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
        DistortionSatelliteRankPerturbLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_perturb_limit_distortion_satellite_rank_cells]
  have h1 : {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        DistortionSatelliteRankPerturbLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        DistortionSatelliteRankPerturbLock c ∧
        MacroscopicWindowCenterMotionLock c ∧
        RemainingBoundaryBackwardFailureLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfs, hmac, hsub, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, hspb, hhsar, hmpo, hdcl, hber, hmr, hds⟩
      exact ⟨hinf, hrem, hfs, hmac, hsub, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, hspb, hhsar, hmpo, hdcl, hber, hmr, hds, macroscopicWindowPeer_center_motion_lock hrem hnotA hmac, remainingBoundary_backward_failure_lock hrem, universal_principalNest_centerMotion_backward_lock c⟩
    · rintro ⟨hinf, hrem, hfs, hmac, hsub, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, hspb, hhsar, hmpo, hdcl, hber, hmr, hds, _, _, _⟩
      exact ⟨hinf, hrem, hfs, hmac, hsub, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hmos, hbfp, hccs, hspb, hhsar, hmpo, hdcl, hber, hmr, hds⟩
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
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        DistortionSatelliteRankPerturbLock c ∧
        RemainingBoundaryBackwardFailureLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, hds⟩
      exact ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, hds, remainingBoundary_backward_failure_lock hrem, universal_principalNest_centerMotion_backward_lock c⟩
    · rintro ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, hds, _, _⟩
      exact ⟨hinf, hrem, hfs, hmic, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, hds⟩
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
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
        DistortionSatelliteRankPerturbLock c ∧
        RemainingBoundaryBackwardFailureLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, hds⟩
      exact ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, hds, remainingBoundary_backward_failure_lock hrem, universal_principalNest_centerMotion_backward_lock c⟩
    · rintro ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, hds, _, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, hpf, hbtw, hss, hbaw, httc, hwc, hbc, hbfp, hccs, hhsar, hdcl, hber, hmr, hds⟩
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
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        DistortionSatelliteRankPerturbLock c ∧
        FixedScalePerturbAndSatelliteMotionLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, hds⟩
      exact ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, hds, hasFixedScalePeer_perturb_and_satellite_motion_lock hfs, universal_principalNest_centerMotion_backward_lock c⟩
    · rintro ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, hds, _, _⟩
      exact ⟨hinf, hhid, hfs, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, hds⟩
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
        MissedReturnsWitness c ∧
        DistortionSatelliteRankPerturbLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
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
        DistortionSatelliteRankPerturbLock c ∧
        PrincipalNestAspectRatioAndCenterMotionLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, hds⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, hds, universal_principalNest_centerMotion_backward_lock c⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, hds, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl, hno12, hnest, hsh, hav, hmg, hmg2, hmg3, hhs, hrfac, hta, hrf, hpo, hpb, hpdf, hpw, hnps, hsw, hmcr, hcp, hmpr, hpf, hmld, hfdb, hss, hfbe, httc, hbsm, hbc, hcll, hccs, hnfp, hhsar, hhst, hdcl, hfc, hber, hmr, hds⟩
  rw [h1, h2, h3, h4, h5]

end
end MandelbrotArea.QuadTransferKoebeRelativeGenericBackwardCenterPrincipalBridge
