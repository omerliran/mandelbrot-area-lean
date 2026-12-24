module

public import MandelbrotArea.QuadTransferKoebeIteratedLogWhitneyShellCrowdBridge
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pass 184: Intrinsic Maximal Window Radius, Global Boundary-Hugging Deficit Iterated-Log
Summability, Pure-C0 gamma-Holder Collar Zero-Area & Subset-Filtered Cell 3 Shell-Crowd Elimination

1. Theorem 1 (boundaryHugging_maxWindowRadius_rigidity):
   Introduces the intrinsic maximal window radius
   maxWindowRadius U := sSup ({0} ∪ {R | 0 < R ∧ R ≤ 1 ∧ Punctures.Shape.Window U R})
   on MandelbrotArea.Periods.components, proves downward monotonicity window_mono, and upgrades
   Cell 1's BoundaryHuggingMacroscopicWindowPeer c from a witness-dependent radius condition to
   an intrinsic geometric lock: for every witnessing (U, r) and every ε > 0, eventually along
   active indices both maxWindowRadius (U k) ≤ (1 + ε) * r k and
   (4 / (1 + ε)^2) * maxWindowRadius (U k) < dist c (central (U k)).val < 4 * maxWindowRadius (U k).
2. Theorem 2 (ae_global_macroWindowScale_summable, ae_global_boundaryHugging_deficit_summable,
   volume_slowScaleMacroscopicWindowPeer_eq_zero, volume_fastBoundaryHuggingMacroscopicWindowPeer_eq_zero):
   Proves via dyadic deficit annuli + Cauchy condensation + Tonelli (zero polar coordinates) that
   for almost every c : ℂ, both the log-free intrinsic window-scale series and the sharp
   boundary-hugging deficit iterated-log series (for EVERY p > 1) converge. Unconditionally
   eliminates both SlowScaleMacroscopicWindowPeer (log-free) and
   FastBoundaryHuggingMacroscopicWindowPeer in Cell 1.
3. Theorem 3 (holder_circle_image_volume_zero, holder_collar_image_volume_le,
   holder_collar_relative_distortion_zero_area):
   Pure-C0 γ-Hölder (γ > 1/2) boundary-circle zero-area theorem, explicit 17 * π * L^2 * δ^(2γ - 1)
   δ-collar area bound, and relative-distortion zero-area theorem on MandelbrotArea.Periods.components
   (zero holomorphicity, zero differentiability, zero injectivity).
4. Theorem 4 (volume_subsetSlowLogShellCrowd_eq_zero, volume_subHarmonicWeightedShellCrowd_eq_zero):
   Upgrades Pass 183's Cell 3 SlowLogShellCrowd elimination to arbitrary positive-weight subsets
   S n ⊆ Fin (m n) in each shell, and derives an explicit quantitative sub-harmonic weighted-multiplicity
   Cell 3 measure-zero theorem.
5. Theorem 5 (volume_infiniteReturns_eq_zero_iff_fivefold_window_deficit_cells):
   Strengthens the unconditional 5-fold open-cell reduction of volume {c | Renorm.InfiniteReturns c} = 0
   by intersecting all 5 open cells with GlobalMacroWindowScaleSummable c and
   GlobalBoundaryHuggingDeficitSummable c alongside GlobalIteratedLogScoreSummable c.
-/

namespace MandelbrotArea.QuadTransferKoebeWindowDeficitHolderCollarBridge

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal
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
open MandelbrotArea.QuadTransferKoebeRelativeGenericBackwardCenterPrincipalBridge
open MandelbrotArea.QuadTransferKoebeCoreNonPorousDeepReturnObstructionBridge
open MandelbrotArea.QuadTransferKoebeInverseBranchContractionHolePostcriticalBridge
open MandelbrotArea.QuadTransferKoebeOptimalSublevelGenericCoverageZetaSaddleBridge
open MandelbrotArea.QuadTransferKoebeGlobalLogScoreRelativeDistortionBridge
open MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge
open MandelbrotArea.QuadTransferKoebeIteratedLogWhitneyShellCrowdBridge

/-! ### Section 1: Intrinsic Maximal Window Radius & Boundary-Hugging Rigidity -/

/-- Downward monotonicity of Punctures.Shape.Window in the radius parameter. -/
public lemma window_mono {U : ↑components} {r R : ℝ}
    (hwin : Punctures.Shape.Window U R) (hr : 0 < r) (hrR : r ≤ R) :
    Punctures.Shape.Window U r := by
  have hsub : ball (central U).val (8 * r) ⊆ ball (central U).val (8 * R) :=
    ball_subset_ball (by linarith)
  exact ⟨mem_ball_self (by linarith),
    fun z hz => hwin.free z (hsub hz),
    hwin.root,
    fun z hz => hwin.only z (hsub hz)⟩

/-- Intrinsic maximal Shape.Window radius (capped at 1) for a hyperbolic component U. -/
@[expose] public noncomputable def maxWindowRadius (U : ↑components) : ℝ :=
  sSup ({(0 : ℝ)} ∪ {R : ℝ | 0 < R ∧ R ≤ 1 ∧ Punctures.Shape.Window U R})

private lemma maxWindowRadius_bddAbove (U : ↑components) :
    BddAbove ({(0 : ℝ)} ∪ {R : ℝ | 0 < R ∧ R ≤ 1 ∧ Punctures.Shape.Window U R}) := by
  refine ⟨1, ?_⟩
  intro x hx
  rcases hx with rfl | ⟨_, hx1, _⟩
  · norm_num
  · exact hx1

public lemma maxWindowRadius_nonneg (U : ↑components) : 0 ≤ maxWindowRadius U :=
  le_csSup (maxWindowRadius_bddAbove U) (Or.inl rfl)

public lemma maxWindowRadius_le_one (U : ↑components) : maxWindowRadius U ≤ 1 := by
  apply csSup_le ((Set.singleton_nonempty (0 : ℝ)).mono Set.subset_union_left)
  intro x hx
  rcases hx with rfl | ⟨_, hx1, _⟩
  · norm_num
  · exact hx1

public lemma le_maxWindowRadius_of_window {U : ↑components} {r : ℝ}
    (hwin : Punctures.Shape.Window U r) (hr : 0 < r) (hr1 : r ≤ 1) :
    r ≤ maxWindowRadius U :=
  le_csSup (maxWindowRadius_bddAbove U) (Or.inr ⟨hr, hr1, hwin⟩)

public lemma window_of_lt_maxWindowRadius {U : ↑components} {r : ℝ}
    (hr : 0 < r) (hlt : r < maxWindowRadius U) :
    Punctures.Shape.Window U r := by
  obtain ⟨R, hRmem, hrR⟩ := exists_lt_of_lt_csSup
    ((Set.singleton_nonempty (0 : ℝ)).mono Set.subset_union_left) hlt
  rcases hRmem with rfl | ⟨_, _, hwin⟩
  · linarith
  · exact window_mono hwin hr hrR.le

/-- Original Theorem 1 (Intrinsic Maximal Window Radius Rigidity on BoundaryHuggingMacroscopicWindowPeer). -/
public theorem boundaryHugging_maxWindowRadius_rigidity
    {c : ℂ} (hbh : BoundaryHuggingMacroscopicWindowPeer c)
    {U : ℕ → ↑components} {r : ℕ → ℝ}
    (hwin : ∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k))
    (hr0 : Tendsto r atTop (𝓝 0))
    (hper : Tendsto (fun k => period (U k)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val < 4 * r k →
      maxWindowRadius (U k) ≤ (1 + ε) * r k ∧
      (4 / (1 + ε) ^ 2) * maxWindowRadius (U k) < dist c (central (U k)).val ∧
      dist c (central (U k)).val < 4 * maxWindowRadius (U k) := by
  have hle_max : ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val < 4 * r k →
      maxWindowRadius (U k) ≤ (1 + ε) * r k := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val < 4 * r k ∧
        (1 + ε) * r k < maxWindowRadius (U k) := by
      refine hnot.mono fun k hk => ?_
      push Not at hk
      exact hk
    let r' : ℕ → ℝ := fun k =>
      if 0 < r k ∧ (1 + ε) * r k < maxWindowRadius (U k) then (1 + ε / 2) * r k else r k
    have hwin' : ∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r' k) := by
      filter_upwards [hwin] with k hk
      dsimp only [r']
      split_ifs with hcond
      · refine window_of_lt_maxWindowRadius (by nlinarith [hcond.1]) ?_
        nlinarith [hcond.1, hcond.2]
      · exact hk
    have hr0' : Tendsto r' atTop (𝓝 0) := by
      have hmul : Tendsto (fun k => (1 + ε / 2) * |r k|) atTop (𝓝 0) := by
        simpa using (hr0.abs.const_mul (1 + ε / 2))
      refine squeeze_zero_norm (fun k => ?_) hmul
      dsimp only [r']
      split_ifs with hcond
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε / 2)]
      · rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (r k)]
    have hbh' := hbh.2 U r' hwin' hr0' hper (ε / 2) (by linarith)
    have hcontra : ∃ᶠ k : ℕ in atTop, False := by
      refine (hfreq.and_eventually hbh').mono fun k ⟨⟨hrpos, hdist, hlt⟩, hk'⟩ => ?_
      have hr'eq : r' k = (1 + ε / 2) * r k := by dsimp only [r']; simp [hrpos, hlt]
      have hr'pos : 0 < r' k := by rw [hr'eq]; nlinarith
      have hdist' : dist c (central (U k)).val < 4 * r' k := by rw [hr'eq]; nlinarith
      have hlow := hk' hr'pos hdist'
      rw [hr'eq] at hlow
      have h1 : (4 / (1 + ε / 2)) * ((1 + ε / 2) * r k) = 4 * r k := by
        field_simp [show (1 + ε / 2 : ℝ) ≠ 0 by linarith]
      linarith
    exact hcontra.exists.choose_spec
  have hlow_r := hbh.2 U r hwin hr0 hper ε hε
  have hr_le1 : ∀ᶠ k in atTop, r k ≤ 1 :=
    hr0.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hwin, hr_le1, hle_max, hlow_r] with k hwk hr1 hmax hlow hrpos hdist
  have hrle : r k ≤ maxWindowRadius (U k) := le_maxWindowRadius_of_window hwk hrpos hr1
  have hmaxk := hmax hrpos hdist
  have hlowk := hlow hrpos hdist
  refine ⟨hmaxk, ?_, by linarith⟩
  have hpos1 : (0 : ℝ) < 1 + ε := by linarith
  have hstep : (4 / (1 + ε) ^ 2) * maxWindowRadius (U k) ≤ (4 / (1 + ε)) * r k := by
    calc (4 / (1 + ε) ^ 2) * maxWindowRadius (U k)
        ≤ (4 / (1 + ε) ^ 2) * ((1 + ε) * r k) :=
          mul_le_mul_of_nonneg_left hmaxk (by positivity)
      _ = (4 / (1 + ε)) * r k := by field_simp [hpos1.ne']
  exact hstep.trans_lt hlowk

/-! ### Section 2: Global Window-Scale & Boundary-Hugging Deficit Iterated-Log Summability -/

/-- Intrinsic boundary-hugging deficit inside ball (central U) (4 * maxWindowRadius U). -/
@[expose] public noncomputable def windowDeficit (c : ℂ) (U : ↑components) : ℝ :=
  1 - dist c (central U).val / (4 * maxWindowRadius U)

/-- Log-free global intrinsic window-scale summability across all hyperbolic components. -/
@[expose] public def GlobalMacroWindowScaleSummable (c : ℂ) : Prop :=
  (∑' U : ↑components,
    ({z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}).indicator
      (fun _ => ENNReal.ofReal (((maxWindowRadius U * jac U) ^ 2)⁻¹)) c) ≠ ⊤

/-- Sharp global boundary-hugging deficit iterated-log summability across all hyperbolic components. -/
@[expose] public def GlobalBoundaryHuggingDeficitSummable (c : ℂ) : Prop :=
  ∀ p : ℝ, 1 < p →
    (∑' U : ↑components,
      ({z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}).indicator
        (fun z => ENNReal.ofReal
          (((maxWindowRadius U * jac U) ^ 2 * windowDeficit z U *
            Real.log (4 + (windowDeficit z U)⁻¹) *
            (Real.log (Real.log (16 + (windowDeficit z U)⁻¹))) ^ p)⁻¹)) c) ≠ ⊤

private lemma volume_attracting_lt_top' : volume attracting < ⊤ :=
  lt_of_le_of_lt (measure_mono all_subset) Interior.finite_M.lt_top

private lemma nnreal_pi_eq_ofReal : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

private lemma pi_div_jac_sq_le_volume (U : ↑components) :
    ENNReal.ofReal (Real.pi / (jac U) ^ 2) ≤ volume U.val := by
  have hfin : volume U.val ≠ ⊤ :=
    measure_ne_top_of_subset (component_sub U) Interior.finite_M
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def]
  apply ENNReal.ofReal_le_ofReal
  have hce : Real.pi ≤ jac U ^ 2 * volume.real U.val := (center_estimate U).2
  have hjac2 : 0 < jac U ^ 2 := sq_pos_of_pos (jac_pos U)
  exact (div_le_iff₀ hjac2).mpr (by linarith)

/-- Original Theorem 2A (Log-Free Global Intrinsic Window-Scale Summability A.E. on ℂ). -/
public theorem ae_global_macroWindowScale_summable :
    ∀ᵐ c ∂volume, GlobalMacroWindowScaleSummable c := by
  let g : ↑components → ℂ → ℝ≥0∞ := fun U =>
    ({z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}).indicator
      (fun _ => ENNReal.ofReal (((maxWindowRadius U * jac U) ^ 2)⁻¹))
  have hmeas : ∀ U, Measurable (g U) := fun U => by
    refine measurable_const.indicator ?_
    exact (MeasurableSet.const _).inter
      (measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const)
  have hint : ∫⁻ c, ∑' U : ↑components, g U c ∂volume < ⊤ := by
    rw [lintegral_tsum (fun U => (hmeas U).aemeasurable)]
    have hbound : ∀ U : ↑components, ∫⁻ c, g U c ∂volume ≤ 16 * volume U.val := by
      intro U
      by_cases hR : 0 < maxWindowRadius U
      · have hset : {z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U} =
            ball (central U).val (4 * maxWindowRadius U) := by
          ext z; simp [mem_ball, hR]
        change ∫⁻ c, ({z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}).indicator
            (fun _ => ENNReal.ofReal (((maxWindowRadius U * jac U) ^ 2)⁻¹)) c ∂volume ≤ _
        rw [hset, lintegral_indicator measurableSet_ball, lintegral_const,
          Measure.restrict_apply_univ, Complex.volume_ball, nnreal_pi_eq_ofReal]
        have hjac : 0 < jac U := jac_pos U
        have hcalc : ENNReal.ofReal (((maxWindowRadius U * jac U) ^ 2)⁻¹) *
            (ENNReal.ofReal (4 * maxWindowRadius U) ^ 2 * ENNReal.ofReal Real.pi) =
            16 * ENNReal.ofReal (Real.pi / (jac U) ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          have h16 : (16 : ℝ≥0∞) = ENNReal.ofReal 16 := by norm_num
          rw [h16, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          field_simp [hR.ne', hjac.ne']
          ring
        rw [hcalc]
        exact mul_le_mul_right (pi_div_jac_sq_le_volume U) 16
      · have hzero : ∀ c, g U c = 0 := fun c => by
          simp [g, hR]
        simp [hzero]
    calc ∑' U : ↑components, ∫⁻ c, g U c ∂volume
        ≤ ∑' U : ↑components, 16 * volume U.val := ENNReal.tsum_le_tsum hbound
      _ = 16 * ∑' U : ↑components, volume U.val := ENNReal.tsum_mul_left
      _ = 16 * volume attracting := by rw [component_sum]
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num) volume_attracting_lt_top'
  exact (ae_lt_top (Measurable.tsum hmeas) hint.ne).mono fun c hc => hc.ne

public theorem volume_not_globalMacroWindowScaleSummable :
    volume {c : ℂ | ¬GlobalMacroWindowScaleSummable c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  exact ae_global_macroWindowScale_summable.mono fun c hc hnot => hnot hc

private lemma deficit_log_lower {k m : ℕ} {t : ℝ}
    (hm_lo : 2 ^ k - 1 ≤ m) (ht_lo : (2 : ℝ) ^ m ≤ t) :
    (Real.log 2 / 2) * (2 : ℝ) ^ k ≤ Real.log (4 + t) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hk : k = 0
  · subst hk
    have h4t : (4 : ℝ) ≤ 4 + t := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      linarith
    have h1 : Real.log 4 ≤ Real.log (4 + t) := Real.log_le_log (by norm_num) h4t
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [pow_zero, mul_one]
    linarith
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hpow_ge : (2 : ℝ) ^ (2 ^ k - 1) ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) hm_lo
    have hle : (2 : ℝ) ^ (2 ^ k - 1) ≤ 4 + t := by linarith
    have hlog_pow : ((2 ^ k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (4 + t) := by
      calc ((2 ^ k - 1 : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (2 ^ k - 1)) := (Real.log_pow 2 (2 ^ k - 1)).symm
        _ ≤ Real.log (4 + t) := Real.log_le_log (by positivity) hle
    have h2k_pos : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have hnat : 2 ^ k ≤ 2 * (2 ^ k - 1) := by omega
    have hreal : (2 : ℝ) ^ k ≤ 2 * ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hdiv : (2 : ℝ) ^ k / 2 ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by linarith
    calc (Real.log 2 / 2) * (2 : ℝ) ^ k
        = ((2 : ℝ) ^ k / 2) * Real.log 2 := by ring
      _ ≤ ((2 ^ k - 1 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hdiv hlog2_pos.le
      _ ≤ Real.log (4 + t) := hlog_pow

private lemma deficit_log_log_lower {k m : ℕ} {t : ℝ}
    (hm_lo : 2 ^ k - 1 ≤ m) (ht_lo : (2 : ℝ) ^ m ≤ t) :
    (Real.log 2 / 4) * ((k : ℝ) + 1) ≤ Real.log (Real.log (16 + t)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht_lo
  have hlog16_gt : (2 : ℝ) < Real.log (16 + t) := by
    have h16 : (16 : ℝ) ≤ 16 + t := by linarith
    have h1 : Real.log 16 ≤ Real.log (16 + t) := Real.log_le_log (by norm_num) h16
    have h2 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    linarith
  by_cases hk : k ≤ 2
  · have hll_ge : Real.log 2 ≤ Real.log (Real.log (16 + t)) :=
      Real.log_le_log (by norm_num) hlog16_gt.le
    have hk_real : (k : ℝ) + 1 ≤ 4 := by
      have : k + 1 ≤ 4 := by omega
      exact_mod_cast this
    calc (Real.log 2 / 4) * ((k : ℝ) + 1)
        ≤ (Real.log 2 / 4) * 4 := mul_le_mul_of_nonneg_left hk_real (by positivity)
      _ = Real.log 2 := by ring
      _ ≤ Real.log (Real.log (16 + t)) := hll_ge
  · push Not at hk
    have hk3 : 3 ≤ k := hk
    have hlog16t : (2 : ℝ) ^ (k - 2) ≤ Real.log (16 + t) := by
      have hle : (2 : ℝ) ^ m ≤ 16 + t := by linarith
      have hlog_pow : (m : ℝ) * Real.log 2 ≤ Real.log (16 + t) := by
        calc (m : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ m) := (Real.log_pow 2 m).symm
          _ ≤ Real.log (16 + t) := Real.log_le_log (by positivity) hle
      have h2k : (2 : ℝ) ^ (k - 2) ≤ (m : ℝ) * Real.log 2 := by
        have hnat : 2 * 2 ^ (k - 2) ≤ m := by
          have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
            conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
            ring
          have hge4 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
          omega
        have hreal : 2 * (2 : ℝ) ^ (k - 2) ≤ (m : ℝ) := by exact_mod_cast hnat
        have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have h := Real.log_two_gt_d9
          linarith
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k - 2) by positivity]
      exact h2k.trans hlog_pow
    have hll_pow : ((k - 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.log (16 + t)) := by
      calc ((k - 2 : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (k - 2)) := (Real.log_pow 2 (k - 2)).symm
        _ ≤ Real.log (Real.log (16 + t)) := Real.log_le_log (by positivity) hlog16t
    have hlin : (k : ℝ) + 1 ≤ 4 * ((k - 2 : ℕ) : ℝ) := by
      have hnat : k + 1 ≤ 4 * (k - 2) := by omega
      exact_mod_cast hnat
    have hdiv : ((k : ℝ) + 1) / 4 ≤ ((k - 2 : ℕ) : ℝ) := by linarith
    calc (Real.log 2 / 4) * ((k : ℝ) + 1)
        = (((k : ℝ) + 1) / 4) * Real.log 2 := by ring
      _ ≤ ((k - 2 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hdiv hlog2_pos.le
      _ ≤ Real.log (Real.log (16 + t)) := hll_pow

private lemma windowDeficit_meas (U : ↑components) : Measurable (fun c : ℂ => windowDeficit c U) := by
  unfold windowDeficit
  exact measurable_const.sub ((continuous_id.dist continuous_const).measurable.div_const _)

private lemma deficit_shell_volume_le {U : ↑components} (hR : 0 < maxWindowRadius U) (m : ℕ) :
    volume {z : ℂ | (1 - ((2 : ℝ) ^ m)⁻¹) * (4 * maxWindowRadius U) ≤ dist z (central U).val ∧
      dist z (central U).val < (1 - ((2 : ℝ) ^ (m + 1))⁻¹) * (4 * maxWindowRadius U)} ≤
      ENNReal.ofReal (16 * Real.pi * (maxWindowRadius U) ^ 2 * ((2 : ℝ) ^ m)⁻¹) := by
  set R : ℝ := maxWindowRadius U
  set r₁ : ℝ := (1 - ((2 : ℝ) ^ m)⁻¹) * (4 * R)
  set r₂ : ℝ := (1 - ((2 : ℝ) ^ (m + 1))⁻¹) * (4 * R)
  have hr₁_nonneg : 0 ≤ r₁ := by
    have h1 : ((2 : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    nlinarith
  have hr₁_lt_r₂ : r₁ < r₂ := by
    have hpow : ((2 : ℝ) ^ (m + 1))⁻¹ < ((2 : ℝ) ^ m)⁻¹ := by
      apply inv_strictAnti₀ (by positivity)
      rw [pow_succ]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    nlinarith
  have hsub : {z : ℂ | r₁ ≤ dist z (central U).val ∧ dist z (central U).val < r₂} ⊆
      ball (central U).val r₂ \ ball (central U).val r₁ := by
    intro z ⟨h1, h2⟩
    exact ⟨mem_ball.mpr h2, fun hmem => not_lt_of_ge h1 (mem_ball.mp hmem)⟩
  have hball_sub : ball (central U).val r₁ ⊆ ball (central U).val r₂ :=
    ball_subset_ball hr₁_lt_r₂.le
  have hfin1 : volume (ball (central U).val r₁) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  calc volume {z : ℂ | r₁ ≤ dist z (central U).val ∧ dist z (central U).val < r₂}
      ≤ volume (ball (central U).val r₂ \ ball (central U).val r₁) := measure_mono hsub
    _ = volume (ball (central U).val r₂) - volume (ball (central U).val r₁) :=
        measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet hfin1
    _ = ENNReal.ofReal (r₂ ^ 2 * Real.pi) - ENNReal.ofReal (r₁ ^ 2 * Real.pi) := by
        rw [Complex.volume_ball, Complex.volume_ball, nnreal_pi_eq_ofReal,
          ← ENNReal.ofReal_pow hr₁_nonneg, ← ENNReal.ofReal_pow (hr₁_nonneg.trans hr₁_lt_r₂.le),
          ← ENNReal.ofReal_mul (sq_nonneg r₂), ← ENNReal.ofReal_mul (sq_nonneg r₁)]
    _ = ENNReal.ofReal ((r₂ ^ 2 - r₁ ^ 2) * Real.pi) := by
        rw [← ENNReal.ofReal_sub _ (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (16 * Real.pi * R ^ 2 * ((2 : ℝ) ^ m)⁻¹) := by
        apply ENNReal.ofReal_le_ofReal
        have hdiff : r₂ - r₁ = ((2 : ℝ) ^ (m + 1))⁻¹ * (4 * R) := by
          dsimp only [r₁, r₂]
          rw [pow_succ, mul_inv]
          ring
        have hsum : r₂ + r₁ ≤ 8 * R := by
          have h1 : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
          have h2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by positivity
          dsimp only [r₁, r₂]
          nlinarith
        have hprod : r₂ ^ 2 - r₁ ^ 2 ≤ 16 * R ^ 2 * ((2 : ℝ) ^ m)⁻¹ := by
          have hfac : r₂ ^ 2 - r₁ ^ 2 = (r₂ - r₁) * (r₂ + r₁) := by ring
          rw [hfac, hdiff]
          calc ((2 : ℝ) ^ (m + 1))⁻¹ * (4 * R) * (r₂ + r₁)
              ≤ ((2 : ℝ) ^ (m + 1))⁻¹ * (4 * R) * (8 * R) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = 16 * R ^ 2 * ((2 : ℝ) ^ m)⁻¹ := by
                rw [pow_succ, mul_inv]; ring
        have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
        nlinarith

private lemma deficit_iterated_log_lintegral_bound {p : ℝ} (hp : 1 < p) (U : ↑components) :
    ∫⁻ c,
      ({z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}).indicator
        (fun z => ENNReal.ofReal
          (((maxWindowRadius U * jac U) ^ 2 * windowDeficit z U *
            Real.log (4 + (windowDeficit z U)⁻¹) *
            (Real.log (Real.log (16 + (windowDeficit z U)⁻¹))) ^ p)⁻¹)) c ∂volume ≤
      ENNReal.ofReal ((64 / Real.log 2) * (4 / Real.log 2) ^ p *
        ∑' k : ℕ, ((k : ℝ) + 1) ^ (-p)) * volume U.val := by
  by_cases hR : 0 < maxWindowRadius U
  · set R : ℝ := maxWindowRadius U
    set D : Set ℂ := {z : ℂ | 0 < R ∧ dist z (central U).val < 4 * R}
    let A : ℕ → Set ℂ := fun m =>
      {z : ℂ | (1 - ((2 : ℝ) ^ m)⁻¹) * (4 * R) ≤ dist z (central U).val ∧
        dist z (central U).val < (1 - ((2 : ℝ) ^ (m + 1))⁻¹) * (4 * R)}
    let B : ℕ → Set ℂ := fun k => ⋃ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), A m
    let f : ℂ → ℝ≥0∞ := fun z =>
      ENNReal.ofReal (((R * jac U) ^ 2 * windowDeficit z U *
        Real.log (4 + (windowDeficit z U)⁻¹) *
        (Real.log (Real.log (16 + (windowDeficit z U)⁻¹))) ^ p)⁻¹)
    have hD_meas : MeasurableSet D :=
      (MeasurableSet.const _).inter
        (measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const)
    have hcov : D ⊆ ⋃ k : ℕ, B k := by
      intro z ⟨_, hdist⟩
      have hdel_pos : 0 < windowDeficit z U := by
        unfold windowDeficit
        have : dist z (central U).val / (4 * R) < 1 := (div_lt_one (by positivity)).mpr hdist
        linarith
      have hdel_le : windowDeficit z U ≤ 1 := by
        unfold windowDeficit
        have : 0 ≤ dist z (central U).val / (4 * R) := div_nonneg dist_nonneg (by positivity)
        linarith
      have hinv_ge : (1 : ℝ) ≤ (windowDeficit z U)⁻¹ := (one_le_inv₀ hdel_pos).mpr hdel_le
      have hex : ∃ m : ℕ, (windowDeficit z U)⁻¹ < (2 : ℝ) ^ (m + 1) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (windowDeficit z U)⁻¹
        refine ⟨N, hN.trans ?_⟩
        have hnat : N < 2 ^ (N + 1) := by
          have h1 := Nat.lt_two_pow_self (n := N)
          have h2 : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        exact_mod_cast hnat
      let m := Nat.find hex
      have hm2 : (windowDeficit z U)⁻¹ < (2 : ℝ) ^ (m + 1) := Nat.find_spec hex
      have hm1 : (2 : ℝ) ^ m ≤ (windowDeficit z U)⁻¹ := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · rw [hm0, pow_zero]; exact hinv_ge
        · have hmin := Nat.find_min hex (Nat.sub_lt hmpos Nat.one_pos)
          push Not at hmin
          rwa [Nat.sub_add_cancel hmpos] at hmin
      have hzA : z ∈ A m := by
        have hdel_le' : windowDeficit z U ≤ ((2 : ℝ) ^ m)⁻¹ := by
          rw [← inv_inv (windowDeficit z U)]
          exact inv_anti₀ (by positivity) hm1
        have hdel_gt' : ((2 : ℝ) ^ (m + 1))⁻¹ < windowDeficit z U := by
          rw [← inv_inv (windowDeficit z U)]
          exact inv_strictAnti₀ (by positivity) hm2
        unfold windowDeficit at hdel_le' hdel_gt'
        constructor
        · have : 1 - ((2 : ℝ) ^ m)⁻¹ ≤ dist z (central U).val / (4 * R) := by linarith
          exact (le_div_iff₀ (by positivity)).mp this
        · have : dist z (central U).val / (4 * R) < 1 - ((2 : ℝ) ^ (m + 1))⁻¹ := by linarith
          exact (div_lt_iff₀ (by positivity)).mp this
      have hexk : ∃ k : ℕ, m + 1 < 2 ^ (k + 1) := by
        refine ⟨m + 1, ?_⟩
        have h1 := Nat.lt_two_pow_self (n := m + 1)
        have h2 : 2 ^ (m + 1) < 2 ^ (m + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      let k := Nat.find hexk
      have hk_hi : m + 1 < 2 ^ (k + 1) := Nat.find_spec hexk
      have hk_lo : 2 ^ k ≤ m + 1 := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rw [hk0, pow_zero]; omega
        · have hmin := Nat.find_min hexk (Nat.sub_lt hkpos Nat.one_pos)
          push Not at hmin
          rwa [Nat.sub_add_cancel hkpos] at hmin
      have hmemIco : m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1) := by
        rw [Finset.mem_Ico]
        have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmemIco, hzA⟩⟩⟩
    have hblock : ∀ k : ℕ,
        ∫⁻ z in B k, f z ∂volume ≤
          ENNReal.ofReal ((64 / Real.log 2) * (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) *
            volume U.val := by
      intro k
      have hB_le : ∫⁻ z in B k, f z ∂volume ≤
          ∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), ∫⁻ z in A m, f z ∂volume := by
        have hBeq : B k = ⋃ m : ↑(Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)), A m.1 := by
          ext z; simp [B]
        rw [hBeq]
        refine (lintegral_iUnion_le _ _).trans_eq ?_
        rw [tsum_fintype]
        exact Finset.sum_coe_sort (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1))
          (fun m => ∫⁻ z in A m, f z ∂volume)
      have hAm_le : ∀ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
          ∫⁻ z in A m, f z ∂volume ≤
            ENNReal.ofReal ((64 * ((2 : ℝ) ^ k)⁻¹ / Real.log 2) *
              (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) * volume U.val := by
        intro m hm
        have hm_lo : 2 ^ k - 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hjac : 0 < jac U := jac_pos U
        set C_km : ℝ :=
          ((R * jac U) ^ 2 * ((2 : ℝ) ^ (m + 1))⁻¹ *
            ((Real.log 2 / 2) * (2 : ℝ) ^ k) *
            ((Real.log 2 / 4) * ((k : ℝ) + 1)) ^ p)⁻¹
        have hC_pos : 0 < C_km := by dsimp only [C_km]; positivity
        have hf_le : ∀ z ∈ A m, f z ≤ ENNReal.ofReal C_km := by
          intro z ⟨hz1, hz2⟩
          apply ENNReal.ofReal_le_ofReal
          have hdel_gt : ((2 : ℝ) ^ (m + 1))⁻¹ < windowDeficit z U := by
            unfold windowDeficit
            have : dist z (central U).val / (4 * R) < 1 - ((2 : ℝ) ^ (m + 1))⁻¹ :=
              (div_lt_iff₀ (by positivity)).mpr hz2
            linarith
          have hdel_le : windowDeficit z U ≤ ((2 : ℝ) ^ m)⁻¹ := by
            unfold windowDeficit
            have : 1 - ((2 : ℝ) ^ m)⁻¹ ≤ dist z (central U).val / (4 * R) :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)).mpr hz1
            linarith
          have hdel_pos : 0 < windowDeficit z U := lt_trans (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (m + 1))⁻¹) hdel_gt
          have hinv_ge : (2 : ℝ) ^ m ≤ (windowDeficit z U)⁻¹ := by
            have := inv_anti₀ hdel_pos hdel_le
            simpa using this
          have hlog_ge : (Real.log 2 / 2) * (2 : ℝ) ^ k ≤ Real.log (4 + (windowDeficit z U)⁻¹) :=
            deficit_log_lower hm_lo hinv_ge
          have hll_ge : (Real.log 2 / 4) * ((k : ℝ) + 1) ≤
              Real.log (Real.log (16 + (windowDeficit z U)⁻¹)) :=
            deficit_log_log_lower hm_lo hinv_ge
          have hll_pow_ge : ((Real.log 2 / 4) * ((k : ℝ) + 1)) ^ p ≤
              (Real.log (Real.log (16 + (windowDeficit z U)⁻¹))) ^ p :=
            Real.rpow_le_rpow (by positivity) hll_ge (by linarith)
          have hden_pos : 0 < (R * jac U) ^ 2 * ((2 : ℝ) ^ (m + 1))⁻¹ *
              ((Real.log 2 / 2) * (2 : ℝ) ^ k) *
              ((Real.log 2 / 4) * ((k : ℝ) + 1)) ^ p := by positivity
          apply inv_anti₀ hden_pos
          have h1 : (R * jac U) ^ 2 * ((2 : ℝ) ^ (m + 1))⁻¹ ≤
              (R * jac U) ^ 2 * windowDeficit z U :=
            mul_le_mul_of_nonneg_left hdel_gt.le (by positivity)
          have h2 : (R * jac U) ^ 2 * ((2 : ℝ) ^ (m + 1))⁻¹ * ((Real.log 2 / 2) * (2 : ℝ) ^ k) ≤
              (R * jac U) ^ 2 * windowDeficit z U * Real.log (4 + (windowDeficit z U)⁻¹) :=
            mul_le_mul h1 hlog_ge (by positivity) (by positivity)
          have hlog4_nn : 0 ≤ Real.log (4 + (windowDeficit z U)⁻¹) :=
            (Real.log_pos (by linarith [hinv_ge, show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)])).le
          exact mul_le_mul h2 hll_pow_ge (by positivity) (by positivity)
        have hAm_meas : MeasurableSet (A m) :=
          (measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable).inter
            (measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const)
        calc ∫⁻ z in A m, f z ∂volume
            ≤ ∫⁻ _ in A m, ENNReal.ofReal C_km ∂volume :=
              setLIntegral_mono_ae' hAm_meas (ae_of_all _ hf_le)
          _ = ENNReal.ofReal C_km * volume (A m) := by rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal C_km * ENNReal.ofReal (16 * Real.pi * R ^ 2 * ((2 : ℝ) ^ m)⁻¹) :=
              mul_le_mul_right (deficit_shell_volume_le hR m) _
          _ = ENNReal.ofReal ((64 * ((2 : ℝ) ^ k)⁻¹ / Real.log 2) *
                (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) *
                ENNReal.ofReal (Real.pi / (jac U) ^ 2) := by
              rw [← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              dsimp only [C_km]
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.rpow_neg (by positivity)]
              have h4 : ((Real.log 2 / 4) ^ p)⁻¹ = (4 / Real.log 2) ^ p := by
                rw [← Real.inv_rpow (by positivity), inv_div]
              rw [mul_inv, mul_inv, mul_inv, mul_inv (a := (Real.log 2 / 4) ^ p), h4, inv_inv, pow_succ]
              field_simp [hR.ne', hjac.ne', hlog2_pos.ne']
              ring
          _ ≤ ENNReal.ofReal ((64 * ((2 : ℝ) ^ k)⁻¹ / Real.log 2) *
                (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) * volume U.val :=
              mul_le_mul_right (pi_div_jac_sq_le_volume U) _
      have hcard : (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
        rw [Nat.card_Ico]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
      calc ∫⁻ z in B k, f z ∂volume
          ≤ ∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), ∫⁻ z in A m, f z ∂volume := hB_le
        _ ≤ ∑ _m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
              ENNReal.ofReal ((64 * ((2 : ℝ) ^ k)⁻¹ / Real.log 2) *
                (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) * volume U.val :=
            Finset.sum_le_sum hAm_le
        _ = ((2 ^ k : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((64 * ((2 : ℝ) ^ k)⁻¹ / Real.log 2) *
              (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) * volume U.val) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = ENNReal.ofReal ((64 / Real.log 2) * (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) *
              volume U.val := by
            rw [← mul_assoc]
            congr 1
            have h2k : ((2 ^ k : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
              rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
            rw [h2k, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp [show ((2 : ℝ) ^ k) ≠ 0 by positivity]
    have hps : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p)) := by
      have h : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
      refine h.congr fun k => ?_
      push_cast
      rw [Real.rpow_neg (by positivity)]
    calc ∫⁻ c, D.indicator f c ∂volume
        = ∫⁻ c in D, f c ∂volume := lintegral_indicator hD_meas f
      _ ≤ ∫⁻ c in ⋃ k : ℕ, B k, f c ∂volume := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ c in B k, f c ∂volume := lintegral_iUnion_le B f
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((64 / Real.log 2) * (4 / Real.log 2) ^ p *
            ((k : ℝ) + 1) ^ (-p)) * volume U.val := ENNReal.tsum_le_tsum hblock
      _ = (∑' k : ℕ, ENNReal.ofReal ((64 / Real.log 2) * (4 / Real.log 2) ^ p *
            ((k : ℝ) + 1) ^ (-p))) * volume U.val := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal ((64 / Real.log 2) * (4 / Real.log 2) ^ p *
            ∑' k : ℕ, ((k : ℝ) + 1) ^ (-p)) * volume U.val := by
          congr 1
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            (hps.mul_left ((64 / Real.log 2) * (4 / Real.log 2) ^ p)), tsum_mul_left]
  · have hzero : ∀ c,
        ({z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}).indicator
          (fun z => ENNReal.ofReal
            (((maxWindowRadius U * jac U) ^ 2 * windowDeficit z U *
              Real.log (4 + (windowDeficit z U)⁻¹) *
              (Real.log (Real.log (16 + (windowDeficit z U)⁻¹))) ^ p)⁻¹)) c = 0 := fun c => by
      simp [hR]
    simp only [hzero, lintegral_zero, zero_le]

private lemma ae_global_boundaryHugging_deficit_summable_fixed {p : ℝ} (hp : 1 < p) :
    ∀ᵐ c ∂volume,
      (∑' U : ↑components,
        ({z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}).indicator
          (fun z => ENNReal.ofReal
            (((maxWindowRadius U * jac U) ^ 2 * windowDeficit z U *
              Real.log (4 + (windowDeficit z U)⁻¹) *
              (Real.log (Real.log (16 + (windowDeficit z U)⁻¹))) ^ p)⁻¹)) c) ≠ ⊤ := by
  let g : ↑components → ℂ → ℝ≥0∞ := fun U =>
    ({z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}).indicator
      (fun z => ENNReal.ofReal
        (((maxWindowRadius U * jac U) ^ 2 * windowDeficit z U *
          Real.log (4 + (windowDeficit z U)⁻¹) *
          (Real.log (Real.log (16 + (windowDeficit z U)⁻¹))) ^ p)⁻¹))
  have hmeas : ∀ U, Measurable (g U) := fun U => by
    refine Measurable.indicator ?_ ?_
    · refine ENNReal.measurable_ofReal.comp (Measurable.inv ?_)
      have hdm := windowDeficit_meas U
      have h1 : Measurable (fun z => (maxWindowRadius U * jac U) ^ 2 * windowDeficit z U) :=
        measurable_const.mul hdm
      have h2 : Measurable (fun z => Real.log (4 + (windowDeficit z U)⁻¹)) :=
        Real.measurable_log.comp (measurable_const.add hdm.inv)
      have h3 : Measurable (fun z => (Real.log (Real.log (16 + (windowDeficit z U)⁻¹))) ^ p) :=
        (Real.measurable_log.comp (Real.measurable_log.comp (measurable_const.add hdm.inv))).pow_const p
      exact (h1.mul h2).mul h3
    · exact (MeasurableSet.const _).inter
        (measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const)
  have hint : ∫⁻ c, ∑' U : ↑components, g U c ∂volume < ⊤ := by
    rw [lintegral_tsum (fun U => (hmeas U).aemeasurable)]
    set C_p : ℝ := (64 / Real.log 2) * (4 / Real.log 2) ^ p * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-p)
    calc ∑' U : ↑components, ∫⁻ c, g U c ∂volume
        ≤ ∑' U : ↑components, ENNReal.ofReal C_p * volume U.val :=
          ENNReal.tsum_le_tsum (fun U => deficit_iterated_log_lintegral_bound hp U)
      _ = ENNReal.ofReal C_p * ∑' U : ↑components, volume U.val := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C_p * volume attracting := by rw [component_sum]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_attracting_lt_top'
  exact (ae_lt_top (Measurable.tsum hmeas) hint.ne).mono fun c hc => hc.ne

/-- Original Theorem 2B (Global Boundary-Hugging Deficit Iterated-Log Summability A.E. on ℂ). -/
public theorem ae_global_boundaryHugging_deficit_summable :
    ∀ᵐ c ∂volume, GlobalBoundaryHuggingDeficitSummable c := by
  have hcount : ∀ᵐ c ∂volume, ∀ n : ℕ,
      (∑' U : ↑components,
        ({z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}).indicator
          (fun z => ENNReal.ofReal
            (((maxWindowRadius U * jac U) ^ 2 * windowDeficit z U *
              Real.log (4 + (windowDeficit z U)⁻¹) *
              (Real.log (Real.log (16 + (windowDeficit z U)⁻¹))) ^ (1 + ((n : ℝ) + 1)⁻¹))⁻¹)) c) ≠ ⊤ :=
    ae_all_iff.mpr fun n =>
      ae_global_boundaryHugging_deficit_summable_fixed
        (lt_add_of_pos_right (1 : ℝ) (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))
  filter_upwards [hcount] with c hc p hp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
  have hp_le : 1 + ((n : ℝ) + 1)⁻¹ ≤ p := by
    have : 1 / ((n : ℝ) + 1) < p - 1 := hn
    rw [one_div] at this
    linarith
  refine ne_top_of_le_ne_top (hc n) (ENNReal.tsum_le_tsum fun U => ?_)
  by_cases hmem : c ∈ {z : ℂ | 0 < maxWindowRadius U ∧ dist z (central U).val < 4 * maxWindowRadius U}
  · simp only [Set.indicator_of_mem hmem]
    apply ENNReal.ofReal_le_ofReal
    have hdel_pos : 0 < windowDeficit c U := by
      unfold windowDeficit
      have : dist c (central U).val / (4 * maxWindowRadius U) < 1 :=
        (div_lt_one (by linarith [hmem.1])).mpr hmem.2
      linarith
    have hdel_le : windowDeficit c U ≤ 1 := by
      unfold windowDeficit
      have : 0 ≤ dist c (central U).val / (4 * maxWindowRadius U) :=
        div_nonneg dist_nonneg (by linarith [hmem.1])
      linarith
    have hinv_ge : (1 : ℝ) ≤ (windowDeficit c U)⁻¹ := (one_le_inv₀ hdel_pos).mpr hdel_le
    have hll_ge : (1 : ℝ) ≤ Real.log (Real.log (16 + (windowDeficit c U)⁻¹)) := by
      have hexp : Real.exp 1 ≤ Real.log (16 + (windowDeficit c U)⁻¹) := by
        have h1 : Real.log 16 ≤ Real.log (16 + (windowDeficit c U)⁻¹) :=
          Real.log_le_log (by norm_num) (by linarith)
        have h2 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        have h3 := Real.log_two_gt_d9
        have h4 := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.log (16 + (windowDeficit c U)⁻¹)) :=
            Real.log_le_log (Real.exp_pos 1) hexp
    have hpow_le : (Real.log (Real.log (16 + (windowDeficit c U)⁻¹))) ^ (1 + ((n : ℝ) + 1)⁻¹) ≤
        (Real.log (Real.log (16 + (windowDeficit c U)⁻¹))) ^ p :=
      Real.rpow_le_rpow_of_exponent_le hll_ge hp_le
    have hR : 0 < maxWindowRadius U := hmem.1
    have hjac : 0 < jac U := jac_pos U
    have hlog4_pos : 0 < Real.log (4 + (windowDeficit c U)⁻¹) :=
      Real.log_pos (by linarith)
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

public theorem volume_not_globalBoundaryHuggingDeficitSummable :
    volume {c : ℂ | ¬GlobalBoundaryHuggingDeficitSummable c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  exact ae_global_boundaryHugging_deficit_summable.mono fun c hc hnot => hnot hc

/-- Cell 1 slow-scale macroscopic-window peer sub-regime (log-free). -/
@[expose] public def SlowScaleMacroscopicWindowPeer (c : ℂ) : Prop :=
  ∃ U : ℕ → ↑components,
    Function.Injective U ∧
    (∀ n, 0 < maxWindowRadius (U n)) ∧
    (∀ n, dist c (central (U n)).val < 4 * maxWindowRadius (U n)) ∧
    (∑' n : ℕ, ENNReal.ofReal (((maxWindowRadius (U n) * jac (U n)) ^ 2)⁻¹)) = ⊤

/-- Original Theorem 2C (Unconditional Log-Free Cell 1 Slow-Scale Elimination). -/
public theorem volume_slowScaleMacroscopicWindowPeer_eq_zero :
    volume {c : ℂ | SlowScaleMacroscopicWindowPeer c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_global_macroWindowScale_summable] with c hglob
  rintro ⟨U, hinj, hRpos, hdist, hdiv⟩
  have hle : (∑' n : ℕ, ENNReal.ofReal (((maxWindowRadius (U n) * jac (U n)) ^ 2)⁻¹)) ≤
      ∑' V : ↑components,
        ({z : ℂ | 0 < maxWindowRadius V ∧ dist z (central V).val < 4 * maxWindowRadius V}).indicator
          (fun _ => ENNReal.ofReal (((maxWindowRadius V * jac V) ^ 2)⁻¹)) c := by
    calc ∑' n : ℕ, ENNReal.ofReal (((maxWindowRadius (U n) * jac (U n)) ^ 2)⁻¹)
        = ∑' n : ℕ,
            ({z : ℂ | 0 < maxWindowRadius (U n) ∧ dist z (central (U n)).val < 4 * maxWindowRadius (U n)}).indicator
              (fun _ => ENNReal.ofReal (((maxWindowRadius (U n) * jac (U n)) ^ 2)⁻¹)) c := by
          refine tsum_congr fun n => ?_
          have hmem : c ∈ {z : ℂ | 0 < maxWindowRadius (U n) ∧ dist z (central (U n)).val < 4 * maxWindowRadius (U n)} :=
            ⟨hRpos n, hdist n⟩
          exact (Set.indicator_of_mem hmem (fun (_ : ℂ) => ENNReal.ofReal (((maxWindowRadius (U n) * jac (U n)) ^ 2)⁻¹))).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun V => ({z : ℂ | 0 < maxWindowRadius V ∧ dist z (central V).val < 4 * maxWindowRadius V}).indicator
            (fun (_ : ℂ) => ENNReal.ofReal (((maxWindowRadius V * jac V) ^ 2)⁻¹)) c)
  rw [hdiv] at hle
  exact hglob (top_unique hle)

/-- Cell 1 fast boundary-hugging macroscopic-window peer sub-regime. -/
@[expose] public def FastBoundaryHuggingMacroscopicWindowPeer (c : ℂ) : Prop :=
  ∃ (U : ℕ → ↑components) (p : ℝ),
    1 < p ∧
    Function.Injective U ∧
    (∀ n, 0 < maxWindowRadius (U n)) ∧
    (∀ n, dist c (central (U n)).val < 4 * maxWindowRadius (U n)) ∧
    (∑' n : ℕ, ENNReal.ofReal
      (((maxWindowRadius (U n) * jac (U n)) ^ 2 * windowDeficit c (U n) *
        Real.log (4 + (windowDeficit c (U n))⁻¹) *
        (Real.log (Real.log (16 + (windowDeficit c (U n))⁻¹))) ^ p)⁻¹)) = ⊤

/-- Original Theorem 2D (Unconditional Cell 1 Fast Boundary-Hugging Elimination). -/
public theorem volume_fastBoundaryHuggingMacroscopicWindowPeer_eq_zero :
    volume {c : ℂ | FastBoundaryHuggingMacroscopicWindowPeer c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_global_boundaryHugging_deficit_summable] with c hglob
  rintro ⟨U, p, hp, hinj, hRpos, hdist, hdiv⟩
  have hle : (∑' n : ℕ, ENNReal.ofReal
      (((maxWindowRadius (U n) * jac (U n)) ^ 2 * windowDeficit c (U n) *
        Real.log (4 + (windowDeficit c (U n))⁻¹) *
        (Real.log (Real.log (16 + (windowDeficit c (U n))⁻¹))) ^ p)⁻¹)) ≤
      ∑' V : ↑components,
        ({z : ℂ | 0 < maxWindowRadius V ∧ dist z (central V).val < 4 * maxWindowRadius V}).indicator
          (fun z => ENNReal.ofReal
            (((maxWindowRadius V * jac V) ^ 2 * windowDeficit z V *
              Real.log (4 + (windowDeficit z V)⁻¹) *
              (Real.log (Real.log (16 + (windowDeficit z V)⁻¹))) ^ p)⁻¹)) c := by
    calc _ = ∑' n : ℕ,
            ({z : ℂ | 0 < maxWindowRadius (U n) ∧ dist z (central (U n)).val < 4 * maxWindowRadius (U n)}).indicator
              (fun z => ENNReal.ofReal
                (((maxWindowRadius (U n) * jac (U n)) ^ 2 * windowDeficit z (U n) *
                  Real.log (4 + (windowDeficit z (U n))⁻¹) *
                  (Real.log (Real.log (16 + (windowDeficit z (U n))⁻¹))) ^ p)⁻¹)) c := by
          refine tsum_congr fun n => ?_
          have hmem : c ∈ {z : ℂ | 0 < maxWindowRadius (U n) ∧ dist z (central (U n)).val < 4 * maxWindowRadius (U n)} :=
            ⟨hRpos n, hdist n⟩
          exact (Set.indicator_of_mem hmem (fun z => ENNReal.ofReal
            (((maxWindowRadius (U n) * jac (U n)) ^ 2 * windowDeficit z (U n) *
              Real.log (4 + (windowDeficit z (U n))⁻¹) *
              (Real.log (Real.log (16 + (windowDeficit z (U n))⁻¹))) ^ p)⁻¹))).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun V => ({z : ℂ | 0 < maxWindowRadius V ∧ dist z (central V).val < 4 * maxWindowRadius V}).indicator
            (fun z => ENNReal.ofReal
              (((maxWindowRadius V * jac V) ^ 2 * windowDeficit z V *
                Real.log (4 + (windowDeficit z V)⁻¹) *
                (Real.log (Real.log (16 + (windowDeficit z V)⁻¹))) ^ p)⁻¹)) c)
  rw [hdiv] at hle
  exact hglob p hp (top_unique hle)

/-! ### Section 3: Pure-C0 γ-Hölder Collar & Boundary Circle Zero-Area Theorems -/

private lemma norm_exp_I_sub_exp_I_le (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I)‖ ≤ |α - β| := by
  have h1 : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((β : ℂ) * Complex.I) =
      Complex.exp ((β : ℂ) * Complex.I) * (Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin ((α - β) / 2)| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have htrig : (Real.cos (α - β) - 1) ^ 2 + Real.sin (α - β) ^ 2 =
        (2 * Real.sin ((α - β) / 2)) ^ 2 := by
      have hc : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
        have := Real.cos_two_mul ((α - β) / 2)
        have hsin2 := Real.sin_sq_add_cos_sq ((α - β) / 2)
        rw [show 2 * ((α - β) / 2) = α - β by ring] at this
        linarith
      have hs : Real.sin (α - β) = 2 * Real.sin ((α - β) / 2) * Real.cos ((α - β) / 2) := by
        have := Real.sin_two_mul ((α - β) / 2)
        rwa [show 2 * ((α - β) / 2) = α - β by ring] at this
      have hsc := Real.sin_sq_add_cos_sq ((α - β) / 2)
      rw [hc, hs]
      nlinarith [sq_nonneg (Real.sin ((α - β) / 2))]
    rw [htrig, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h2]
  have hsin : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

private lemma exists_angle_grid_close (z : ℂ) (hz : z ≠ 0) {N : ℕ} (hN : 0 < N) :
    ∃ j : Fin N,
      ‖z / ‖z‖ - Complex.exp (((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
        2 * Real.pi / (N : ℝ) := by
  let θ : ℝ := Complex.arg z
  let α : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
  have hα_nonneg : 0 ≤ α := by
    dsimp only [α, θ]
    split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg z]
  have hα_lt : α < 2 * Real.pi := by
    dsimp only [α, θ]
    split_ifs with h
    · linarith [Complex.arg_le_pi z, Real.pi_pos]
    · linarith
  have hexp_eq : Complex.exp ((α : ℂ) * Complex.I) = z / ‖z‖ := by
    have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    have hpol := Complex.norm_mul_exp_arg_mul_I z
    have harg_eq : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [α]
      split_ifs
      · rfl
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [harg_eq]
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hpol)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let t : ℝ := α * (N : ℝ) / (2 * Real.pi)
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_lt : t < (N : ℝ) := by
    dsimp only [t]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  let k : ℕ := Nat.floor t
  have hk_lt : k < N := by
    exact_mod_cast (Nat.floor_le ht_nonneg).trans_lt ht_lt
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  rw [← hexp_eq]
  refine (norm_exp_I_sub_exp_I_le α (2 * Real.pi * (k : ℝ) / (N : ℝ))).trans ?_
  have h1 : (k : ℝ) ≤ t := Nat.floor_le ht_nonneg
  have h2 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hlo : 2 * Real.pi * (k : ℝ) / (N : ℝ) ≤ α := by
    have : (k : ℝ) * (2 * Real.pi) ≤ α * (N : ℝ) := (le_div_iff₀ (by positivity)).mp h1
    rw [div_le_iff₀ hNpos]; linarith
  have hhi : α - 2 * Real.pi * (k : ℝ) / (N : ℝ) ≤ 2 * Real.pi / (N : ℝ) := by
    have : α * (N : ℝ) < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp h2
    have hdiv : α < ((k : ℝ) + 1) * (2 * Real.pi) / (N : ℝ) := (lt_div_iff₀ hNpos).mpr this
    have heq : ((k : ℝ) + 1) * (2 * Real.pi) / (N : ℝ) - 2 * Real.pi * (k : ℝ) / (N : ℝ) =
        2 * Real.pi / (N : ℝ) := by ring
    linarith
  rw [abs_of_nonneg (by linarith)]
  exact hhi

/-- Original Theorem 3A (Pure-C0 γ-Hölder Circle Zero-Area Theorem). -/
public theorem holder_circle_image_volume_zero
    {f : ℂ → ℂ} {γ L : ℝ} (hγ : (1 : ℝ) / 2 < γ) (hL : 0 ≤ L)
    (hhold : ∀ x ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.sphere (0 : ℂ) 1,
      dist (f x) (f y) ≤ L * (dist x y) ^ γ) :
    volume (f '' Metric.sphere (0 : ℂ) 1) = 0 := by
  have hbound : ∀ N : ℕ, 0 < N →
      volume (f '' Metric.sphere (0 : ℂ) 1) ≤
        ENNReal.ofReal (Real.pi * L ^ 2 * (2 * Real.pi) ^ (2 * γ) * ((N : ℝ) ^ (1 - 2 * γ))) := by
    intro N hN
    let pt : Fin N → ℂ := fun j => Complex.exp (((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
    have hpt_mem : ∀ j : Fin N, pt j ∈ Metric.sphere (0 : ℂ) 1 := fun j => by
      rw [Metric.mem_sphere, dist_zero_right]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsub : f '' Metric.sphere (0 : ℂ) 1 ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin N)), closedBall (f (pt j)) (L * (2 * Real.pi / (N : ℝ)) ^ γ) := by
      rintro _ ⟨z, hz, rfl⟩
      have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
      have hz0 : z ≠ 0 := by intro h; simp [h] at hnorm
      obtain ⟨j, hj⟩ := exists_angle_grid_close z hz0 hN
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_univ j, mem_closedBall.mpr ?_⟩⟩
      have hdist_z : dist z (pt j) ≤ 2 * Real.pi / (N : ℝ) := by
        rw [dist_eq_norm]
        simpa [pt, hnorm] using hj
      calc dist (f z) (f (pt j))
          ≤ L * (dist z (pt j)) ^ γ := hhold z hz (pt j) (hpt_mem j)
        _ ≤ L * (2 * Real.pi / (N : ℝ)) ^ γ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist_z (by linarith)) hL
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc volume (f '' Metric.sphere (0 : ℂ) 1)
        ≤ volume (⋃ j ∈ (Finset.univ : Finset (Fin N)),
            closedBall (f (pt j)) (L * (2 * Real.pi / (N : ℝ)) ^ γ)) :=
          measure_mono hsub
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin N)),
            volume (closedBall (f (pt j)) (L * (2 * Real.pi / (N : ℝ)) ^ γ)) :=
          measure_biUnion_finset_le Finset.univ _
      _ = ((N : ℕ) : ℝ≥0∞) *
            (ENNReal.ofReal (L * (2 * Real.pi / (N : ℝ)) ^ γ) ^ 2 * ENNReal.ofReal Real.pi) := by
          simp [Complex.volume_closedBall, nnreal_pi_eq_ofReal]
      _ = ENNReal.ofReal (Real.pi * L ^ 2 * (2 * Real.pi) ^ (2 * γ) * ((N : ℝ) ^ (1 - 2 * γ))) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          have hNcast : ((N : ℕ) : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
          rw [hNcast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_pow, ← Real.rpow_natCast ((2 * Real.pi / (N : ℝ)) ^ γ) 2,
            ← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) hNpos.le,
            show γ * ((2 : ℕ) : ℝ) = 2 * γ by push_cast; ring,
            Real.rpow_sub hNpos, Real.rpow_one]
          ring
  have htend : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (Real.pi * L ^ 2 * (2 * Real.pi) ^ (2 * γ) * ((N : ℝ) ^ (1 - 2 * γ))))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - 2 * γ)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * γ - 1)).comp tendsto_natCast_atTop_atTop
      refine h.congr fun N => ?_
      dsimp only [Function.comp_apply]
      congr 1; ring
    simpa using hpow.const_mul (Real.pi * L ^ 2 * (2 * Real.pi) ^ (2 * γ))
  exact le_zero_iff.mp
    (ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun N hN => hbound N hN⟩))

/-- Original Theorem 3B (Pure-C0 γ-Hölder δ-Collar Area Bound). -/
public theorem holder_collar_image_volume_le
    {f : ℂ → ℂ} {γ L δ : ℝ}
    (hγ : (1 : ℝ) / 2 < γ) (hL : 0 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hhold : ∀ x, 1 - δ ≤ ‖x‖ → ‖x‖ ≤ 1 → ∀ y, 1 - δ ≤ ‖y‖ → ‖y‖ ≤ 1 →
      dist (f x) (f y) ≤ L * (dist x y) ^ γ) :
    volume (f '' {z : ℂ | 1 - δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) ≤
      ENNReal.ofReal (17 * Real.pi * L ^ 2 * δ ^ (2 * γ - 1)) := by
  let N : ℕ := Nat.ceil (4 * Real.pi / δ)
  have hN_ge : 4 * Real.pi / δ ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_pos : 0 < N := by exact_mod_cast hN_pos_real
  have hN_le : (N : ℝ) ≤ 17 / δ := by
    have hceil : (N : ℝ) < 4 * Real.pi / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have ha : 4 * Real.pi / δ ≤ 16 / δ := div_le_div_of_nonneg_right (by linarith) hδ0.le
    have hb : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hc : 16 / δ + 1 / δ = 17 / δ := by ring
    linarith
  let r₀ : ℝ := 1 - δ / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hr₀_le1 : r₀ ≤ 1 := by dsimp only [r₀]; linarith
  let pt : Fin N → ℂ := fun j =>
    (r₀ : ℂ) * Complex.exp (((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hpt_norm : ∀ j : Fin N, ‖pt j‖ = r₀ := fun j => by
    dsimp only [pt]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsub : f '' {z : ℂ | 1 - δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin N)), closedBall (f (pt j)) (L * δ ^ γ) := by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    obtain ⟨j, hj⟩ := exists_angle_grid_close z hz0 hN_pos
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_univ j, mem_closedBall.mpr ?_⟩⟩
    have hdist_z : dist z (pt j) ≤ δ := by
      rw [dist_eq_norm]
      set u : ℂ := Complex.exp (((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
      have hdecomp : z - pt j =
          ((‖z‖ - r₀ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) + (r₀ : ℂ) * (z / (‖z‖ : ℂ) - u) := by
        have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        change z - (r₀ : ℂ) * u = _
        push_cast
        field_simp [hne]
        ring
      rw [hdecomp]
      have hnorm_unit : ‖z / (‖z‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos, div_self hz_pos.ne']
      have hrad : |‖z‖ - r₀| ≤ δ / 2 := by
        rw [abs_le]
        dsimp only [r₀]
        constructor <;> linarith
      have hang : 2 * Real.pi / (N : ℝ) ≤ δ / 2 := by
        rw [div_le_iff₀ hN_pos_real]
        have : 4 * Real.pi ≤ (N : ℝ) * δ := (div_le_iff₀ hδ0).mp hN_ge
        linarith
      calc ‖((‖z‖ - r₀ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) + (r₀ : ℂ) * (z / (‖z‖ : ℂ) - u)‖
          ≤ ‖((‖z‖ - r₀ : ℝ) : ℂ) * (z / (‖z‖ : ℂ))‖ + ‖(r₀ : ℂ) * (z / (‖z‖ : ℂ) - u)‖ := norm_add_le _ _
        _ = |‖z‖ - r₀| * 1 + r₀ * ‖z / (‖z‖ : ℂ) - u‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₀_pos, hnorm_unit]
        _ ≤ δ / 2 + 1 * (2 * Real.pi / (N : ℝ)) := by
            have := mul_le_mul hr₀_le1 hj (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ δ := by linarith
    calc dist (f z) (f (pt j))
        ≤ L * (dist z (pt j)) ^ γ :=
          hhold z hz1 hz2 (pt j) (by rw [hpt_norm]; dsimp only [r₀]; linarith)
            (by rw [hpt_norm]; exact hr₀_le1)
      _ ≤ L * δ ^ γ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist_z (by linarith)) hL
  calc volume (f '' {z : ℂ | 1 - δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
      ≤ volume (⋃ j ∈ (Finset.univ : Finset (Fin N)), closedBall (f (pt j)) (L * δ ^ γ)) :=
        measure_mono hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin N)), volume (closedBall (f (pt j)) (L * δ ^ γ)) :=
        measure_biUnion_finset_le Finset.univ _
    _ = ((N : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (L * δ ^ γ) ^ 2 * ENNReal.ofReal Real.pi) := by
        simp [Complex.volume_closedBall, nnreal_pi_eq_ofReal]
    _ ≤ ENNReal.ofReal (17 * Real.pi * L ^ 2 * δ ^ (2 * γ - 1)) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        have hNcast : ((N : ℕ) : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
        rw [hNcast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hpow : (L * δ ^ γ) ^ 2 = L ^ 2 * δ ^ (2 * γ) := by
          rw [mul_pow, ← Real.rpow_natCast (δ ^ γ) 2, ← Real.rpow_mul hδ0.le]
          congr 2; push_cast; ring
        rw [hpow, Real.rpow_sub hδ0, Real.rpow_one]
        calc (N : ℝ) * (L ^ 2 * δ ^ (2 * γ) * Real.pi)
            ≤ (17 / δ) * (L ^ 2 * δ ^ (2 * γ) * Real.pi) :=
              mul_le_mul_of_nonneg_right hN_le (by positivity)
          _ = 17 * Real.pi * L ^ 2 * (δ ^ (2 * γ) / δ) := by ring

/-- Original Theorem 3C (Pure-C0 γ-Hölder Collar Relative-Distortion Zero-Area Theorem on
MandelbrotArea.Periods.components). -/
public theorem holder_collar_relative_distortion_zero_area
    {K : ↑components → Set ℂ} {f : ↑components → ℂ → ℂ}
    {γ : ℝ} {L δ : ↑components → ℝ}
    (hγ : (1 : ℝ) / 2 < γ)
    (hmeas : ∀ U, MeasurableSet (K U))
    (hL : ∀ U, 0 < L U)
    (hδ0 : ∀ U, 0 < δ U)
    (hδ1 : ∀ U, δ U ≤ 1 / 2)
    (hhold : ∀ U x, 1 - δ U ≤ ‖x‖ → ‖x‖ ≤ 1 → ∀ y, 1 - δ U ≤ ‖y‖ → ‖y‖ ≤ 1 →
      dist (f U x) (f U y) ≤ L U * (dist x y) ^ γ)
    (hcov : ∀ U, K U ⊆ f U '' {z : ℂ | 1 - δ U ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) :
    volume {c : ℂ | ∃ U : ℕ → ↑components, Function.Injective U ∧
      (∀ n, c ∈ K (U n)) ∧
      (∑' n : ℕ, ENNReal.ofReal
        (((L (U n) * jac (U n)) ^ 2 * (δ (U n)) ^ (2 * γ - 1))⁻¹)) = ⊤} = 0 := by
  let C : ↑components → ℝ := fun U =>
    17 * (L U * jac U) ^ 2 * (δ U) ^ (2 * γ - 1)
  have hCpos : ∀ U, 0 < C U := fun U => by
    have := hL U; have := jac_pos U; have := hδ0 U
    dsimp only [C]; positivity
  have hbound : ∀ U, volume (K U) ≤ ENNReal.ofReal (C U) * volume U.val := fun U => by
    have hjac : 0 < jac U := jac_pos U
    calc volume (K U)
        ≤ volume (f U '' {z : ℂ | 1 - δ U ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) := measure_mono (hcov U)
      _ ≤ ENNReal.ofReal (17 * Real.pi * (L U) ^ 2 * (δ U) ^ (2 * γ - 1)) :=
          holder_collar_image_volume_le hγ (hL U).le (hδ0 U) (hδ1 U) (hhold U)
      _ = ENNReal.ofReal (C U) * ENNReal.ofReal (Real.pi / (jac U) ^ 2) := by
          rw [← ENNReal.ofReal_mul (hCpos U).le]
          congr 1; dsimp only [C]; field_simp [hjac.ne']
      _ ≤ ENNReal.ofReal (C U) * volume U.val :=
          mul_le_mul_right (pi_div_jac_sq_le_volume U) _
  have hzero := relative_distortion_zero_area hmeas hCpos hbound
  refine measure_mono_null (fun c hc => ?_) hzero
  rcases hc with ⟨U, hinj, hmem, hdiv⟩
  refine ⟨U, hinj, hmem, ?_⟩
  have hscale : (∑' n : ℕ, ENNReal.ofReal ((C (U n))⁻¹)) =
      ENNReal.ofReal ((17 : ℝ)⁻¹) *
        ∑' n : ℕ, ENNReal.ofReal (((L (U n) * jac (U n)) ^ 2 * (δ (U n)) ^ (2 * γ - 1))⁻¹) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; dsimp only [C]; ring
  rw [hscale, hdiv, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

/-! ### Section 4: Subset-Filtered & Quantitative Cell 3 Shell-Crowd Elimination -/

/-- Subset-filtered slow-log shell crowding in Cell 3. -/
@[expose] public def SubsetSlowLogShellCrowd (c : ℂ) : Prop :=
  ∃ (η r₀ : ℝ), 0 < η ∧ 0 < r₀ ∧
    ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components) (S : ∀ n : ℕ, Finset (Fin (m n))),
      let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
      (∀ n, Function.Injective (fun i : Fin (m n) => V n i.castSucc)) ∧
      (∀ n (i : Fin (m n)),
        ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
          attracting ∩ {z : ℂ | r n / 4 < dist c z ∧ dist c z < 3 * r n}) ∧
      (∀ n, η ≤ ∑ i ∈ S n, (Real.sqrt (score c (V n i.castSucc)))⁻¹) ∧
      ∃ p : ℝ, 1 < p ∧ ¬Summable (fun n : ℕ =>
        (∑ i ∈ S n, Real.log (4 + score c (V n i.castSucc)) *
          (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹)

/-- Original Theorem 4A (Unconditional Zero-Area Elimination of SubsetSlowLogShellCrowd in Cell 3). -/
public theorem volume_subsetSlowLogShellCrowd_eq_zero :
    volume {c : ℂ | c ∉ attracting ∧ SubsetSlowLogShellCrowd c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_global_iterated_log_score_summable] with c hglob
  rintro ⟨hout, η, r₀, hη, hr₀, m, V, S, hinj_shell, hball, hlower, p, hp, hndiv⟩
  have hglobal_p := hglob hout p hp
  let w : ↑components → ℝ := fun U =>
    Real.log (4 + score c U) * (Real.log (Real.log (16 + score c U))) ^ p
  have hs_pos : ∀ U : ↑components, (1 : ℝ) / 16 ≤ score c U := fun U => by
    have hnotmem : c ∉ ball (central U).val (1 / (4 * jac U)) := fun hmem => by
      apply hout
      rw [← components_cover]
      exact mem_iUnion.mpr ⟨U, (center_estimate U).1 hmem⟩
    rw [mem_ball, not_lt] at hnotmem
    have hjac : 0 < jac U := jac_pos U
    have hmul : (1 : ℝ) / 4 ≤ dist c (central U).val * jac U := by
      have := mul_le_mul_of_nonneg_right hnotmem hjac.le
      rwa [show 1 / (4 * jac U) * jac U = 1 / 4 by field_simp [hjac.ne']] at this
    unfold score
    nlinarith
  have hw_pos : ∀ U : ↑components, 0 < w U := fun U => by
    have hs := hs_pos U
    have hlog4 : 0 < Real.log (4 + score c U) := Real.log_pos (by linarith)
    have hlog16 : 1 < Real.log (16 + score c U) := by
      have h1 : Real.log 16 ≤ Real.log (16 + score c U) := Real.log_le_log (by norm_num) (by linarith)
      have h2 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      have h3 := Real.log_two_gt_d9
      linarith
    have hll : 0 < Real.log (Real.log (16 + score c U)) := Real.log_pos hlog16
    dsimp only [w]; positivity
  let ι := Σ n : ℕ, {i : Fin (m n) // i ∈ S n}
  let W : ι → ↑components := fun x => V x.1 x.2.1.castSucc
  have hW_inj : Function.Injective W := by
    rintro ⟨n₁, ⟨i₁, _⟩⟩ ⟨n₂, ⟨i₂, _⟩⟩ heq
    dsimp only [W] at heq
    by_cases hn : n₁ = n₂
    · subst hn
      have hi : i₁ = i₂ := hinj_shell n₁ heq
      subst hi; rfl
    · exact absurd heq (multiScaleShellCrowd_shells_pairwise_disjoint hr₀ hball hn i₁ i₂)
  have htsum_ne_top :
      (∑' x : ι, ENNReal.ofReal ((score c (W x) * w (W x))⁻¹)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hglobal_p ?_
    calc ∑' x : ι, ENNReal.ofReal ((score c (W x) * w (W x))⁻¹)
        ≤ ∑' U : ↑components, ENNReal.ofReal ((score c U * w U)⁻¹) :=
          ENNReal.tsum_comp_le_tsum_of_injective hW_inj
            (fun U => ENNReal.ofReal ((score c U * w U)⁻¹))
      _ = ∑' U : ↑components,
            ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
              (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) := by
          refine tsum_congr fun U => ?_
          dsimp only [w]; rw [mul_assoc]
  have hterm_nonneg : ∀ n (i : Fin (m n)), 0 ≤ (score c (V n i.castSucc) * w (V n i.castSucc))⁻¹ :=
    fun n i => by have := hs_pos (V n i.castSucc); have := hw_pos (V n i.castSucc); positivity
  have htsum_shell_ne_top :
      (∑' n : ℕ, ENNReal.ofReal (∑ i ∈ S n, (score c (V n i.castSucc) * w (V n i.castSucc))⁻¹)) ≠ ⊤ := by
    have heq : (∑' n : ℕ, ENNReal.ofReal (∑ i ∈ S n, (score c (V n i.castSucc) * w (V n i.castSucc))⁻¹)) =
        ∑' x : ι, ENNReal.ofReal ((score c (W x) * w (W x))⁻¹) := by
      rw [ENNReal.tsum_sigma']
      refine tsum_congr fun n => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hterm_nonneg n i), tsum_fintype]
      exact (Finset.sum_attach (S n) (fun i => ENNReal.ofReal ((score c (V n i.castSucc) * w (V n i.castSucc))⁻¹))).symm
    rw [heq]
    exact htsum_ne_top
  have hsumm_shell : Summable (fun n : ℕ =>
      ∑ i ∈ S n, (score c (V n i.castSucc) * w (V n i.castSucc))⁻¹) :=
    (ENNReal.summable_toReal htsum_shell_ne_top).congr fun n =>
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hterm_nonneg n i)
  have hcs : ∀ n : ℕ,
      η ^ 2 * (∑ i ∈ S n, w (V n i.castSucc))⁻¹ ≤
        ∑ i ∈ S n, (score c (V n i.castSucc) * w (V n i.castSucc))⁻¹ := by
    intro n
    have hsq : (∑ i ∈ S n, (Real.sqrt (score c (V n i.castSucc)))⁻¹) ^ 2 ≤
        (∑ i ∈ S n, (score c (V n i.castSucc) * w (V n i.castSucc))⁻¹) *
        (∑ i ∈ S n, w (V n i.castSucc)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (S n)
        (fun i => (Real.sqrt (score c (V n i.castSucc) * w (V n i.castSucc)))⁻¹)
        (fun i => Real.sqrt (w (V n i.castSucc)))
      have hlhs : ∑ i ∈ S n,
          (Real.sqrt (score c (V n i.castSucc) * w (V n i.castSucc)))⁻¹ *
            Real.sqrt (w (V n i.castSucc)) =
          ∑ i ∈ S n, (Real.sqrt (score c (V n i.castSucc)))⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hs := hs_pos (V n i.castSucc)
        have hw := hw_pos (V n i.castSucc)
        rw [Real.sqrt_mul (by linarith), mul_inv, mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hw), mul_one]
      have hrhs1 : ∑ i ∈ S n, ((Real.sqrt (score c (V n i.castSucc) * w (V n i.castSucc)))⁻¹) ^ 2 =
          ∑ i ∈ S n, (score c (V n i.castSucc) * w (V n i.castSucc))⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hs := hs_pos (V n i.castSucc); have hw := hw_pos (V n i.castSucc)
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      have hrhs2 : ∑ i ∈ S n, (Real.sqrt (w (V n i.castSucc))) ^ 2 =
          ∑ i ∈ S n, w (V n i.castSucc) := by
        refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hw_pos _).le
      rwa [hlhs, hrhs1, hrhs2] at h
    have hη_sq : η ^ 2 ≤ (∑ i ∈ S n, (Real.sqrt (score c (V n i.castSucc)))⁻¹) ^ 2 :=
      pow_le_pow_left₀ hη.le (hlower n) 2
    have hS_ne : (S n).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h := hlower n
      rw [hempty, Finset.sum_empty] at h
      linarith
    have hsum_w_pos : 0 < ∑ i ∈ S n, w (V n i.castSucc) :=
      Finset.sum_pos (fun i _ => hw_pos _) hS_ne
    rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hsum_w_pos]
    linarith
  have hsumm_inv : Summable (fun n : ℕ => (∑ i ∈ S n, w (V n i.castSucc))⁻¹) := by
    have hscaled : Summable (fun n : ℕ => η ^ 2 * (∑ i ∈ S n, w (V n i.castSucc))⁻¹) :=
      Summable.of_nonneg_of_le (fun n => by
        have : 0 ≤ ∑ i ∈ S n, w (V n i.castSucc) := Finset.sum_nonneg fun i _ => (hw_pos _).le
        positivity) hcs hsumm_shell
    exact (hscaled.mul_left ((η ^ 2)⁻¹)).congr fun n => by
      field_simp [hη.ne']
  exact hndiv hsumm_inv

/-- Original Theorem 4B (Quantitative Sub-Harmonic Weighted-Multiplicity Elimination in Cell 3). -/
public theorem volume_subHarmonicWeightedShellCrowd_eq_zero :
    volume {c : ℂ | c ∉ attracting ∧
      ∃ (η r₀ C p : ℝ), 0 < η ∧ 0 < r₀ ∧ 0 < C ∧ 1 < p ∧
        ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components) (S : ∀ n : ℕ, Finset (Fin (m n))),
          let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
          (∀ n, Function.Injective (fun i : Fin (m n) => V n i.castSucc)) ∧
          (∀ n (i : Fin (m n)),
            ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
              attracting ∩ {z : ℂ | r n / 4 < dist c z ∧ dist c z < 3 * r n}) ∧
          (∀ n, η ≤ ∑ i ∈ S n, (Real.sqrt (score c (V n i.castSucc)))⁻¹) ∧
          (∀ n, ∑ i ∈ S n, Real.log (4 + score c (V n i.castSucc)) *
            (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p ≤ C * ((n : ℝ) + 1))} = 0 := by
  refine measure_mono_null ?_ volume_subsetSlowLogShellCrowd_eq_zero
  rintro c ⟨hout, η, r₀, C, p, hη, hr₀, hC, hp, m, V, S, hinj, hball, hlower, hwt⟩
  refine ⟨hout, η, r₀, hη, hr₀, m, V, S, hinj, hball, hlower, p, hp, ?_⟩
  intro hsumm
  have hharm : Summable (fun n : ℕ => (C * ((n : ℝ) + 1))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsumm
    have hS_ne : (S n).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h := hlower n; rw [hempty, Finset.sum_empty] at h; linarith
    have hsum_pos : 0 < ∑ i ∈ S n, Real.log (4 + score c (V n i.castSucc)) *
        (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p := by
      refine Finset.sum_pos (fun i _ => ?_) hS_ne
      have hs : 0 ≤ score c (V n i.castSucc) := by unfold score; positivity
      have hlog4 : 0 < Real.log (4 + score c (V n i.castSucc)) := Real.log_pos (by linarith)
      have hlog16 : 1 < Real.log (16 + score c (V n i.castSucc)) := by
        have h1 : Real.log 16 ≤ Real.log (16 + score c (V n i.castSucc)) :=
          Real.log_le_log (by norm_num) (by linarith)
        have h2 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        have h3 := Real.log_two_gt_d9
        linarith
      have hll : 0 < Real.log (Real.log (16 + score c (V n i.castSucc))) := Real.log_pos hlog16
      positivity
    exact inv_anti₀ hsum_pos (hwt n)
  have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
    have := hharm.mul_left C
    exact this.congr fun n => by rw [mul_inv]; field_simp [hC.ne']
  have h2 : Summable (fun n : ℕ => ((n : ℝ))⁻¹) := by
    rw [← summable_nat_add_iff 1]
    exact h1.congr fun n => by push_cast; rfl
  exact Real.not_summable_natCast_inv h2

/-! ### Section 5: Updated 5-Fold Open-Cell Reduction with Window-Scale & Deficit Summability -/

/-- Original Theorem 5 (Unconditional 5-Fold Open-Cell Reduction with Global Window-Scale &
Boundary-Hugging Deficit Iterated-Log Summability). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_window_deficit_cells :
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
        PrincipalNestAspectRatioAndCenterMotionLock c ∧
        CoreNonPorousLeapFreeWitness c ∧
        NonAmpleDeepReturnObstructionLock c ∧
        InverseBranchContractionHolePostcriticalWitness c ∧
        OptimalSublevelAndDistortionRimLock c ∧
        RemainingBoundaryGenericCoverageObstructionLock c ∧
        GlobalLogScoreSummable c ∧
        GlobalIteratedLogScoreSummable c ∧
        GlobalMacroWindowScaleSummable c ∧
        GlobalBoundaryHuggingDeficitSummable c} = 0 ∧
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
        PrincipalNestAspectRatioAndCenterMotionLock c ∧
        CoreNonPorousLeapFreeWitness c ∧
        NonAmpleDeepReturnObstructionLock c ∧
        InverseBranchContractionHolePostcriticalWitness c ∧
        OptimalSublevelAndDistortionRimLock c ∧
        RemainingBoundaryGenericCoverageObstructionLock c ∧
        GlobalLogScoreSummable c ∧
        GlobalIteratedLogScoreSummable c ∧
        GlobalMacroWindowScaleSummable c ∧
        GlobalBoundaryHuggingDeficitSummable c} = 0 ∧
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
        PrincipalNestAspectRatioAndCenterMotionLock c ∧
        CoreNonPorousLeapFreeWitness c ∧
        NonAmpleDeepReturnObstructionLock c ∧
        InverseBranchContractionHolePostcriticalWitness c ∧
        OptimalSublevelAndDistortionRimLock c ∧
        RemainingBoundaryGenericCoverageObstructionLock c ∧
        GlobalLogScoreSummable c ∧
        GlobalIteratedLogScoreSummable c ∧
        GlobalMacroWindowScaleSummable c ∧
        GlobalBoundaryHuggingDeficitSummable c} = 0 ∧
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
        PrincipalNestAspectRatioAndCenterMotionLock c ∧
        CoreNonPorousLeapFreeWitness c ∧
        NonAmpleDeepReturnObstructionLock c ∧
        InverseBranchContractionHolePostcriticalWitness c ∧
        OptimalSublevelAndDistortionRimLock c ∧
        GlobalLogScoreSummable c ∧
        GlobalIteratedLogScoreSummable c ∧
        GlobalMacroWindowScaleSummable c ∧
        GlobalBoundaryHuggingDeficitSummable c} = 0 ∧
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
        PrincipalNestAspectRatioAndCenterMotionLock c ∧
        CoreNonPorousLeapFreeWitness c ∧
        NonAmpleDeepReturnObstructionLock c ∧
        InverseBranchContractionHolePostcriticalWitness c ∧
        OptimalSublevelAndDistortionRimLock c ∧
        GlobalLogScoreSummable c ∧
        GlobalIteratedLogScoreSummable c ∧
        GlobalMacroWindowScaleSummable c ∧
        GlobalBoundaryHuggingDeficitSummable c} = 0 := by
  have hdrop : ∀ S : Set ℂ,
      volume S = 0 ↔
        volume (S ∩ {c : ℂ | GlobalMacroWindowScaleSummable c ∧
          GlobalBoundaryHuggingDeficitSummable c}) = 0 := fun S => by
    constructor
    · intro hS
      exact measure_mono_null Set.inter_subset_left hS
    · intro hI
      have hsub : S ⊆ (S ∩ {c : ℂ | GlobalMacroWindowScaleSummable c ∧
          GlobalBoundaryHuggingDeficitSummable c}) ∪
          {c : ℂ | ¬GlobalMacroWindowScaleSummable c} ∪
          {c : ℂ | ¬GlobalBoundaryHuggingDeficitSummable c} := by
        intro c hc
        by_cases h1 : GlobalMacroWindowScaleSummable c
        · by_cases h2 : GlobalBoundaryHuggingDeficitSummable c
          · exact Or.inl (Or.inl ⟨hc, h1, h2⟩)
          · exact Or.inr h2
        · exact Or.inl (Or.inr h1)
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff, measure_union_null_iff]
      exact ⟨⟨hI, volume_not_globalMacroWindowScaleSummable⟩,
        volume_not_globalBoundaryHuggingDeficitSummable⟩
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_iterated_log_score_cells]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
end MandelbrotArea.QuadTransferKoebeWindowDeficitHolderCollarBridge
