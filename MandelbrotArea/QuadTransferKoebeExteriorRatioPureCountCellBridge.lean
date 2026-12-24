module

public import MandelbrotArea.QuadTransferKoebeWindowDeficitHolderCollarBridge
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pass 185: Global All-Scale Exterior Window-Ratio Summability (Cell 2), Intrinsic Scale-Blowup
on Cell 1, Score-Free Pure-Count Cell 3 Elimination & Pointwise Hidden-Component Score Summability (Cell 4)

1. Theorem 1 (ae_global_exteriorWindowRatio_summable, volume_boundedRatioSlowScaleMicroscopicWindowPeer_eq_zero,
   volume_slowRatioMicroscopicWindowPeer_eq_zero):
   Proves via dyadic exterior annuli + Cauchy condensation + Tonelli (zero polar coordinates) that
   for a.e. c : ℂ and EVERY p > 1, the exterior window-ratio iterated-log series
     ∑' U, 1_{4*R*(U) ≤ dist c (central U)} * ((R*(U)*jac U)^2 * ρ^2 * log(4+ρ^2) * (log log(16+ρ^2))^p)⁻¹
   converges, where ρ = dist c (central U) / (4 * maxWindowRadius U) ≥ 1. Crucially, R*(U)*jac U
   lies completely OUTSIDE the log/log-log factors (strictly sharper than GlobalIteratedLogScoreSummable
   on Cell 2 MicroscopicWindowPeer). Unconditionally eliminates both bounded-ratio log-free slow-scale
   and all-scale slow-ratio MicroscopicWindowPeer regimes.
2. Theorem 2 (macroscopicWindowPeer_injective_subseq_maxWindowRadius_summable,
   strictInteriorMacroscopicWindowPeer_deficit_lower_bound):
   Extracts an injective active subsequence on Cell 1 MacroscopicWindowPeer with log-free
   ∑' j, ((maxWindowRadius (U (φ j)) * jac (U (φ j)))^2)⁻¹ ≠ ⊤ for a.e. c, and proves the intrinsic
   deficit separation ε / (1 + ε) ≤ windowDeficit c (U k) on StrictInteriorMacroscopicWindowPeer.
3. Theorem 3 (volume_pureCountSlowLogShellCrowd_eq_zero):
   Score-free pure-count Cell 3 elimination via pigeonhole weight splitting + Pass 184's
   volume_subsetSlowLogShellCrowd_eq_zero: eliminates any Cell 3 shell crowd (with arbitrary
   unbounded/oscillating scores and arbitrary non-monotone counts m n) whenever
   ∑_n (m n * log(4 + (m n)^2) * (log log(16 + (m n)^2))^p)⁻¹ diverges for some p > 1.
4. Theorem 4 (hidden_pointwise_score_tsum_ne_top, volume_infiniteReturns_eq_zero_iff_fivefold_exterior_ratio_cells):
   Proves pointwise log-free ∑' U, (score c U)⁻¹ ≠ ⊤ on every c ∈ Periods.hidden (Cell 4), and
   intersects all 5 open cells with GlobalExteriorWindowRatioSummable c.
-/

namespace MandelbrotArea.QuadTransferKoebeExteriorRatioPureCountCellBridge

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
open MandelbrotArea.QuadTransferKoebeWindowDeficitHolderCollarBridge

/-! ### Shared Helpers -/

private lemma volume_attracting_lt_top'' : volume attracting < ⊤ :=
  lt_of_le_of_lt (measure_mono all_subset) Interior.finite_M.lt_top

private lemma nnreal_pi_eq_ofReal' : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

private lemma pi_div_jac_sq_le_volume' (U : ↑components) :
    ENNReal.ofReal (Real.pi / (jac U) ^ 2) ≤ volume U.val := by
  have hfin : volume U.val ≠ ⊤ :=
    measure_ne_top_of_subset (component_sub U) Interior.finite_M
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def]
  apply ENNReal.ofReal_le_ofReal
  have hce : Real.pi ≤ jac U ^ 2 * volume.real U.val := (center_estimate U).2
  have hjac2 : 0 < jac U ^ 2 := sq_pos_of_pos (jac_pos U)
  exact (div_le_iff₀ hjac2).mpr (by linarith)

private lemma dyadic_log_lower {k m : ℕ} {t : ℝ}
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

private lemma dyadic_log_log_lower {k m : ℕ} {t : ℝ}
    (hm_lo : 2 ^ k - 1 ≤ m) (ht_lo : (2 : ℝ) ^ m ≤ t) :
    (Real.log 2 / 4) * ((k : ℝ) + 1) ≤ Real.log (Real.log (16 + t)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht_lo
  have hlog16_gt : (2 : ℝ) < Real.log (16 + t) := by
    have h16 : (16 : ℝ) ≤ 16 + t := by linarith
    have h1 : Real.log 16 ≤ Real.log (16 + t) := Real.log_le_log (by norm_num) h16
    have h2 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by have h := Real.log_two_gt_d9; linarith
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
        have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by have h := Real.log_two_gt_d9; linarith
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

/-! ### Section 1: Cell 2 — Global All-Scale Exterior Window-Ratio Iterated-Log Summability -/

/-- Exterior window ratio `dist c (central U) / (4 * maxWindowRadius U)`. -/
@[expose] public noncomputable def exteriorWindowRatio (c : ℂ) (U : ↑components) : ℝ :=
  dist c (central U).val / (4 * maxWindowRadius U)

/-- Global all-scale exterior window-ratio iterated-log summability across all hyperbolic
components. Crucially, `(maxWindowRadius U * jac U)^2` lies OUTSIDE the log/log-log factors. -/
@[expose] public def GlobalExteriorWindowRatioSummable (c : ℂ) : Prop :=
  ∀ p : ℝ, 1 < p →
    (∑' U : ↑components,
      ({z : ℂ | 0 < maxWindowRadius U ∧ 4 * maxWindowRadius U ≤ dist z (central U).val}).indicator
        (fun z => ENNReal.ofReal
          (((maxWindowRadius U * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2 *
            Real.log (4 + (exteriorWindowRatio z U) ^ 2) *
            (Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2))) ^ p)⁻¹)) c) ≠ ⊤

private lemma exteriorWindowRatio_meas (U : ↑components) :
    Measurable (fun c : ℂ => exteriorWindowRatio c U) := by
  unfold exteriorWindowRatio
  exact (continuous_id.dist continuous_const).measurable.div_const _

private lemma exterior_ratio_lintegral_bound {p : ℝ} (hp : 1 < p) (U : ↑components) :
    ∫⁻ c,
      ({z : ℂ | 0 < maxWindowRadius U ∧ 4 * maxWindowRadius U ≤ dist z (central U).val}).indicator
        (fun z => ENNReal.ofReal
          (((maxWindowRadius U * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2 *
            Real.log (4 + (exteriorWindowRatio z U) ^ 2) *
            (Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2))) ^ p)⁻¹)) c ∂volume ≤
      ENNReal.ofReal ((64 / Real.log 2) * (4 / Real.log 2) ^ p *
        ∑' k : ℕ, ((k : ℝ) + 1) ^ (-p)) * volume U.val := by
  by_cases hR : 0 < maxWindowRadius U
  · set R : ℝ := maxWindowRadius U
    set D : Set ℂ := {z : ℂ | 0 < R ∧ 4 * R ≤ dist z (central U).val}
    let A : ℕ → Set ℂ := fun m =>
      {z : ℂ | (2 : ℝ) ^ m ≤ (exteriorWindowRatio z U) ^ 2 ∧
        (exteriorWindowRatio z U) ^ 2 < (2 : ℝ) ^ (m + 1)}
    let B : ℕ → Set ℂ := fun k => ⋃ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), A m
    let f : ℂ → ℝ≥0∞ := fun z =>
      ENNReal.ofReal (((R * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2 *
        Real.log (4 + (exteriorWindowRatio z U) ^ 2) *
        (Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2))) ^ p)⁻¹)
    have hD_meas : MeasurableSet D :=
      (MeasurableSet.const _).inter
        (measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable)
    have hcov : D ⊆ ⋃ k : ℕ, B k := by
      intro z ⟨_, hdist⟩
      have hρ_ge1 : (1 : ℝ) ≤ exteriorWindowRatio z U := by
        unfold exteriorWindowRatio
        exact (one_le_div (by positivity)).mpr hdist
      have hρsq_ge1 : (1 : ℝ) ≤ (exteriorWindowRatio z U) ^ 2 := by nlinarith
      have hex : ∃ m : ℕ, (exteriorWindowRatio z U) ^ 2 < (2 : ℝ) ^ (m + 1) := by
        obtain ⟨N, hN⟩ := exists_nat_gt ((exteriorWindowRatio z U) ^ 2)
        refine ⟨N, hN.trans ?_⟩
        have hnat : N < 2 ^ (N + 1) := by
          have h1 := Nat.lt_two_pow_self (n := N)
          have h2 : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        exact_mod_cast hnat
      let m := Nat.find hex
      have hm2 : (exteriorWindowRatio z U) ^ 2 < (2 : ℝ) ^ (m + 1) := Nat.find_spec hex
      have hm1 : (2 : ℝ) ^ m ≤ (exteriorWindowRatio z U) ^ 2 := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · rw [hm0, pow_zero]; exact hρsq_ge1
        · have hmin := Nat.find_min hex (Nat.sub_lt hmpos Nat.one_pos)
          push Not at hmin
          rwa [Nat.sub_add_cancel hmpos] at hmin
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
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmemIco, ⟨hm1, hm2⟩⟩⟩⟩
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
          ((R * jac U) ^ 2 * (2 : ℝ) ^ m *
            ((Real.log 2 / 2) * (2 : ℝ) ^ k) *
            ((Real.log 2 / 4) * ((k : ℝ) + 1)) ^ p)⁻¹
        have hC_pos : 0 < C_km := by dsimp only [C_km]; positivity
        have hf_le : ∀ z ∈ A m, f z ≤ ENNReal.ofReal C_km := by
          intro z ⟨hz1, _⟩
          apply ENNReal.ofReal_le_ofReal
          have hlog_ge : (Real.log 2 / 2) * (2 : ℝ) ^ k ≤ Real.log (4 + (exteriorWindowRatio z U) ^ 2) :=
            dyadic_log_lower hm_lo hz1
          have hll_ge : (Real.log 2 / 4) * ((k : ℝ) + 1) ≤
              Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2)) :=
            dyadic_log_log_lower hm_lo hz1
          have hll_pow_ge : ((Real.log 2 / 4) * ((k : ℝ) + 1)) ^ p ≤
              (Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2))) ^ p :=
            Real.rpow_le_rpow (by positivity) hll_ge (by linarith)
          have hden_pos : 0 < (R * jac U) ^ 2 * (2 : ℝ) ^ m *
              ((Real.log 2 / 2) * (2 : ℝ) ^ k) * ((Real.log 2 / 4) * ((k : ℝ) + 1)) ^ p := by positivity
          apply inv_anti₀ hden_pos
          have h1 : (R * jac U) ^ 2 * (2 : ℝ) ^ m ≤ (R * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2 :=
            mul_le_mul_of_nonneg_left hz1 (by positivity)
          have h2 : (R * jac U) ^ 2 * (2 : ℝ) ^ m * ((Real.log 2 / 2) * (2 : ℝ) ^ k) ≤
              (R * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2 * Real.log (4 + (exteriorWindowRatio z U) ^ 2) :=
            mul_le_mul h1 hlog_ge (by positivity) (by positivity)
          have hlog4_nn : 0 ≤ Real.log (4 + (exteriorWindowRatio z U) ^ 2) :=
            (Real.log_pos (by linarith [hz1, show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)])).le
          exact mul_le_mul h2 hll_pow_ge (by positivity) (by positivity)
        have hAm_meas : MeasurableSet (A m) :=
          (measurableSet_le measurable_const ((exteriorWindowRatio_meas U).pow_const 2)).inter
            (measurableSet_lt ((exteriorWindowRatio_meas U).pow_const 2) measurable_const)
        have hAm_vol : volume (A m) ≤ ENNReal.ofReal (32 * Real.pi * R ^ 2 * (2 : ℝ) ^ m) := by
          have hsub : A m ⊆ ball (central U).val (4 * R * Real.sqrt ((2 : ℝ) ^ (m + 1))) := by
            intro z ⟨_, hz2⟩
            rw [mem_ball]
            have hρ_nn : 0 ≤ exteriorWindowRatio z U := by unfold exteriorWindowRatio; positivity
            have hρ_lt : exteriorWindowRatio z U < Real.sqrt ((2 : ℝ) ^ (m + 1)) := by
              rw [← Real.sqrt_sq hρ_nn]
              exact Real.sqrt_lt_sqrt (sq_nonneg _) hz2
            unfold exteriorWindowRatio at hρ_lt
            have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * R)).mp hρ_lt
            linarith
          calc volume (A m)
              ≤ volume (ball (central U).val (4 * R * Real.sqrt ((2 : ℝ) ^ (m + 1)))) := measure_mono hsub
            _ = ENNReal.ofReal (32 * Real.pi * R ^ 2 * (2 : ℝ) ^ m) := by
                rw [Complex.volume_ball, nnreal_pi_eq_ofReal',
                  ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [mul_pow, Real.sq_sqrt (by positivity), pow_succ]
                ring
        calc ∫⁻ z in A m, f z ∂volume
            ≤ ∫⁻ _ in A m, ENNReal.ofReal C_km ∂volume :=
              setLIntegral_mono_ae' hAm_meas (ae_of_all _ hf_le)
          _ = ENNReal.ofReal C_km * volume (A m) := by rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal C_km * ENNReal.ofReal (32 * Real.pi * R ^ 2 * (2 : ℝ) ^ m) :=
              mul_le_mul_right hAm_vol _
          _ = ENNReal.ofReal ((64 * ((2 : ℝ) ^ k)⁻¹ / Real.log 2) *
                (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) *
                ENNReal.ofReal (Real.pi / (jac U) ^ 2) := by
              rw [← ENNReal.ofReal_mul hC_pos.le, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              dsimp only [C_km]
              rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
              have h4 : ((Real.log 2 / 4) ^ p)⁻¹ = (4 / Real.log 2) ^ p := by
                rw [← Real.inv_rpow (by positivity), inv_div]
              rw [mul_inv, mul_inv, mul_inv, mul_inv (a := (Real.log 2 / 4) ^ p), h4]
              field_simp [hR.ne', hjac.ne', hlog2_pos.ne']
              ring
          _ ≤ ENNReal.ofReal ((64 * ((2 : ℝ) ^ k)⁻¹ / Real.log 2) *
                (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) * volume U.val :=
              mul_le_mul_right (pi_div_jac_sq_le_volume' U) _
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
        ({z : ℂ | 0 < maxWindowRadius U ∧ 4 * maxWindowRadius U ≤ dist z (central U).val}).indicator
          (fun z => ENNReal.ofReal
            (((maxWindowRadius U * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2 *
              Real.log (4 + (exteriorWindowRatio z U) ^ 2) *
              (Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2))) ^ p)⁻¹)) c = 0 := fun c => by
      simp [hR]
    simp only [hzero, lintegral_zero, zero_le]

private lemma ae_global_exteriorWindowRatio_summable_fixed {p : ℝ} (hp : 1 < p) :
    ∀ᵐ c ∂volume,
      (∑' U : ↑components,
        ({z : ℂ | 0 < maxWindowRadius U ∧ 4 * maxWindowRadius U ≤ dist z (central U).val}).indicator
          (fun z => ENNReal.ofReal
            (((maxWindowRadius U * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2 *
              Real.log (4 + (exteriorWindowRatio z U) ^ 2) *
              (Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2))) ^ p)⁻¹)) c) ≠ ⊤ := by
  let g : ↑components → ℂ → ℝ≥0∞ := fun U =>
    ({z : ℂ | 0 < maxWindowRadius U ∧ 4 * maxWindowRadius U ≤ dist z (central U).val}).indicator
      (fun z => ENNReal.ofReal
        (((maxWindowRadius U * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2 *
          Real.log (4 + (exteriorWindowRatio z U) ^ 2) *
          (Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2))) ^ p)⁻¹))
  have hmeas : ∀ U, Measurable (g U) := fun U => by
    refine Measurable.indicator ?_ ?_
    · refine ENNReal.measurable_ofReal.comp (Measurable.inv ?_)
      have hrm := (exteriorWindowRatio_meas U).pow_const 2
      have h1 : Measurable (fun z => (maxWindowRadius U * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2) :=
        measurable_const.mul hrm
      have h2 : Measurable (fun z => Real.log (4 + (exteriorWindowRatio z U) ^ 2)) :=
        Real.measurable_log.comp (measurable_const.add hrm)
      have h3 : Measurable (fun z => (Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2))) ^ p) :=
        (Real.measurable_log.comp (Real.measurable_log.comp (measurable_const.add hrm))).pow_const p
      exact (h1.mul h2).mul h3
    · exact (MeasurableSet.const _).inter
        (measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable)
  have hint : ∫⁻ c, ∑' U : ↑components, g U c ∂volume < ⊤ := by
    rw [lintegral_tsum (fun U => (hmeas U).aemeasurable)]
    set C_p : ℝ := (64 / Real.log 2) * (4 / Real.log 2) ^ p * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-p)
    calc ∑' U : ↑components, ∫⁻ c, g U c ∂volume
        ≤ ∑' U : ↑components, ENNReal.ofReal C_p * volume U.val :=
          ENNReal.tsum_le_tsum (fun U => exterior_ratio_lintegral_bound hp U)
      _ = ENNReal.ofReal C_p * ∑' U : ↑components, volume U.val := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C_p * volume attracting := by rw [component_sum]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_attracting_lt_top''
  exact (ae_lt_top (Measurable.tsum hmeas) hint.ne).mono fun c hc => hc.ne

/-- Original Theorem 1A (Global All-Scale Exterior Window-Ratio Summability A.E. on ℂ). -/
public theorem ae_global_exteriorWindowRatio_summable :
    ∀ᵐ c ∂volume, GlobalExteriorWindowRatioSummable c := by
  have hcount : ∀ᵐ c ∂volume, ∀ n : ℕ,
      (∑' U : ↑components,
        ({z : ℂ | 0 < maxWindowRadius U ∧ 4 * maxWindowRadius U ≤ dist z (central U).val}).indicator
          (fun z => ENNReal.ofReal
            (((maxWindowRadius U * jac U) ^ 2 * (exteriorWindowRatio z U) ^ 2 *
              Real.log (4 + (exteriorWindowRatio z U) ^ 2) *
              (Real.log (Real.log (16 + (exteriorWindowRatio z U) ^ 2))) ^ (1 + ((n : ℝ) + 1)⁻¹))⁻¹)) c) ≠ ⊤ :=
    ae_all_iff.mpr fun n =>
      ae_global_exteriorWindowRatio_summable_fixed
        (lt_add_of_pos_right (1 : ℝ) (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))
  filter_upwards [hcount] with c hc p hp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
  have hp_le : 1 + ((n : ℝ) + 1)⁻¹ ≤ p := by
    have : 1 / ((n : ℝ) + 1) < p - 1 := hn
    rw [one_div] at this; linarith
  refine ne_top_of_le_ne_top (hc n) (ENNReal.tsum_le_tsum fun U => ?_)
  by_cases hmem : c ∈ {z : ℂ | 0 < maxWindowRadius U ∧ 4 * maxWindowRadius U ≤ dist z (central U).val}
  · simp only [Set.indicator_of_mem hmem]
    apply ENNReal.ofReal_le_ofReal
    have hR : 0 < maxWindowRadius U := hmem.1
    have hρ_ge1 : (1 : ℝ) ≤ exteriorWindowRatio c U := by
      unfold exteriorWindowRatio; exact (one_le_div (by positivity)).mpr hmem.2
    have hρsq_ge1 : (1 : ℝ) ≤ (exteriorWindowRatio c U) ^ 2 := by nlinarith
    have hll_ge : (1 : ℝ) ≤ Real.log (Real.log (16 + (exteriorWindowRatio c U) ^ 2)) := by
      have hexp : Real.exp 1 ≤ Real.log (16 + (exteriorWindowRatio c U) ^ 2) := by
        have h1 : Real.log 16 ≤ Real.log (16 + (exteriorWindowRatio c U) ^ 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        have h2 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        have h3 := Real.log_two_gt_d9; have h4 := Real.exp_one_lt_d9; linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.log (16 + (exteriorWindowRatio c U) ^ 2)) :=
            Real.log_le_log (Real.exp_pos 1) hexp
    have hpow_le : (Real.log (Real.log (16 + (exteriorWindowRatio c U) ^ 2))) ^ (1 + ((n : ℝ) + 1)⁻¹) ≤
        (Real.log (Real.log (16 + (exteriorWindowRatio c U) ^ 2))) ^ p :=
      Real.rpow_le_rpow_of_exponent_le hll_ge hp_le
    have hjac : 0 < jac U := jac_pos U
    have hlog4_pos : 0 < Real.log (4 + (exteriorWindowRatio c U) ^ 2) := Real.log_pos (by linarith)
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]

public theorem volume_not_globalExteriorWindowRatioSummable :
    volume {c : ℂ | ¬GlobalExteriorWindowRatioSummable c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  exact ae_global_exteriorWindowRatio_summable.mono fun c hc hnot => hnot hc

/-- Cell 2 slow-ratio microscopic-window peer sub-regime. -/
@[expose] public def SlowRatioMicroscopicWindowPeer (c : ℂ) : Prop :=
  ∃ (U : ℕ → ↑components) (p : ℝ),
    1 < p ∧
    Function.Injective U ∧
    (∀ n, 0 < maxWindowRadius (U n)) ∧
    (∀ n, 4 * maxWindowRadius (U n) ≤ dist c (central (U n)).val) ∧
    (∑' n : ℕ, ENNReal.ofReal
      (((maxWindowRadius (U n) * jac (U n)) ^ 2 * (exteriorWindowRatio c (U n)) ^ 2 *
        Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) *
        (Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2))) ^ p)⁻¹)) = ⊤

/-- Original Theorem 1B (Unconditional All-Scale Cell 2 Slow-Ratio Elimination). -/
public theorem volume_slowRatioMicroscopicWindowPeer_eq_zero :
    volume {c : ℂ | SlowRatioMicroscopicWindowPeer c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_global_exteriorWindowRatio_summable] with c hglob
  rintro ⟨U, p, hp, hinj, hRpos, hdist, hdiv⟩
  have hle : (∑' n : ℕ, ENNReal.ofReal
      (((maxWindowRadius (U n) * jac (U n)) ^ 2 * (exteriorWindowRatio c (U n)) ^ 2 *
        Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) *
        (Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2))) ^ p)⁻¹)) ≤
      ∑' V : ↑components,
        ({z : ℂ | 0 < maxWindowRadius V ∧ 4 * maxWindowRadius V ≤ dist z (central V).val}).indicator
          (fun z => ENNReal.ofReal
            (((maxWindowRadius V * jac V) ^ 2 * (exteriorWindowRatio z V) ^ 2 *
              Real.log (4 + (exteriorWindowRatio z V) ^ 2) *
              (Real.log (Real.log (16 + (exteriorWindowRatio z V) ^ 2))) ^ p)⁻¹)) c := by
    calc _ = ∑' n : ℕ,
            ({z : ℂ | 0 < maxWindowRadius (U n) ∧ 4 * maxWindowRadius (U n) ≤ dist z (central (U n)).val}).indicator
              (fun z => ENNReal.ofReal
                (((maxWindowRadius (U n) * jac (U n)) ^ 2 * (exteriorWindowRatio z (U n)) ^ 2 *
                  Real.log (4 + (exteriorWindowRatio z (U n)) ^ 2) *
                  (Real.log (Real.log (16 + (exteriorWindowRatio z (U n)) ^ 2))) ^ p)⁻¹)) c := by
          refine tsum_congr fun n => ?_
          have hmem : c ∈ {z : ℂ | 0 < maxWindowRadius (U n) ∧ 4 * maxWindowRadius (U n) ≤ dist z (central (U n)).val} :=
            ⟨hRpos n, hdist n⟩
          exact (Set.indicator_of_mem hmem (fun z => ENNReal.ofReal
            (((maxWindowRadius (U n) * jac (U n)) ^ 2 * (exteriorWindowRatio z (U n)) ^ 2 *
              Real.log (4 + (exteriorWindowRatio z (U n)) ^ 2) *
              (Real.log (Real.log (16 + (exteriorWindowRatio z (U n)) ^ 2))) ^ p)⁻¹))).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun V => ({z : ℂ | 0 < maxWindowRadius V ∧ 4 * maxWindowRadius V ≤ dist z (central V).val}).indicator
            (fun z => ENNReal.ofReal
              (((maxWindowRadius V * jac V) ^ 2 * (exteriorWindowRatio z V) ^ 2 *
                Real.log (4 + (exteriorWindowRatio z V) ^ 2) *
                (Real.log (Real.log (16 + (exteriorWindowRatio z V) ^ 2))) ^ p)⁻¹)) c)
  rw [hdiv] at hle
  exact hglob p hp (top_unique hle)

/-- Original Theorem 1C (Unconditional Log-Free Bounded-Ratio Cell 2 Elimination):
For any bounded exterior ratio `M ≥ 1`, any injective sequence with
`4 * R*(U n) ≤ dist c (central (U n)) ≤ 4 * M * R*(U n)` and diverging `∑' n, ((R*(U n) * jac (U n))^2)⁻¹`
has planar measure zero (NO log factor). -/
public theorem volume_boundedRatioSlowScaleMicroscopicWindowPeer_eq_zero :
    volume {c : ℂ | ∃ (M : ℝ) (U : ℕ → ↑components),
      1 ≤ M ∧ Function.Injective U ∧
      (∀ n, 0 < maxWindowRadius (U n)) ∧
      (∀ n, 4 * maxWindowRadius (U n) ≤ dist c (central (U n)).val) ∧
      (∀ n, dist c (central (U n)).val ≤ 4 * M * maxWindowRadius (U n)) ∧
      (∑' n : ℕ, ENNReal.ofReal (((maxWindowRadius (U n) * jac (U n)) ^ 2)⁻¹)) = ⊤} = 0 := by
  refine measure_mono_null ?_ volume_slowRatioMicroscopicWindowPeer_eq_zero
  rintro c ⟨M, U, hM, hinj, hRpos, hlo, hhi, hdiv⟩
  refine ⟨U, 2, by norm_num, hinj, hRpos, hlo, ?_⟩
  set K : ℝ := M ^ 2 * Real.log (4 + M ^ 2) * (Real.log (Real.log (16 + M ^ 2))) ^ (2 : ℝ)
  have hK_pos : 0 < K := by
    have hlog4 : 0 < Real.log (4 + M ^ 2) := Real.log_pos (by nlinarith)
    have hlog16 : 1 < Real.log (16 + M ^ 2) := by
      have h1 : Real.log 16 ≤ Real.log (16 + M ^ 2) := Real.log_le_log (by norm_num) (by nlinarith)
      have h2 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      have h3 := Real.log_two_gt_d9; linarith
    have hll : 0 < Real.log (Real.log (16 + M ^ 2)) := Real.log_pos hlog16
    dsimp only [K]; positivity
  have hle : ENNReal.ofReal (K⁻¹) *
      (∑' n : ℕ, ENNReal.ofReal (((maxWindowRadius (U n) * jac (U n)) ^ 2)⁻¹)) ≤
      ∑' n : ℕ, ENNReal.ofReal
        (((maxWindowRadius (U n) * jac (U n)) ^ 2 * (exteriorWindowRatio c (U n)) ^ 2 *
          Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) *
          (Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2))) ^ (2 : ℝ))⁻¹) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hR := hRpos n
    have hjac := jac_pos (U n)
    have hρ_ge1 : 1 ≤ exteriorWindowRatio c (U n) := by
      unfold exteriorWindowRatio; exact (one_le_div (by positivity)).mpr (hlo n)
    have hρ_leM : exteriorWindowRatio c (U n) ≤ M := by
      unfold exteriorWindowRatio; exact (div_le_iff₀ (by positivity)).mpr (by linarith [hhi n])
    have hρsq_le : (exteriorWindowRatio c (U n)) ^ 2 ≤ M ^ 2 := by nlinarith
    have hlog4_le : Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) ≤ Real.log (4 + M ^ 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog16_le : Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2) ≤ Real.log (16 + M ^ 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog16_pos : 0 < Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2) :=
      Real.log_pos (by nlinarith)
    have hll_le : Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2)) ≤
        Real.log (Real.log (16 + M ^ 2)) :=
      Real.log_le_log hlog16_pos hlog16_le
    have hll_nn : 0 ≤ Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2)) := by
      have h1 : (1 : ℝ) < Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2) := by
        have ha : Real.log 16 ≤ Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2) :=
          Real.log_le_log (by norm_num) (by nlinarith)
        have hb : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        have hc := Real.log_two_gt_d9; linarith
      exact (Real.log_pos h1).le
    have hll_pow_le : (Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2))) ^ (2 : ℝ) ≤
        (Real.log (Real.log (16 + M ^ 2))) ^ (2 : ℝ) :=
      Real.rpow_le_rpow hll_nn hll_le (by norm_num)
    have hlog4_pos : 0 < Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) :=
      Real.log_pos (by nlinarith)
    have hprod_le : (exteriorWindowRatio c (U n)) ^ 2 *
        Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) *
        (Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2))) ^ (2 : ℝ) ≤ K := by
      dsimp only [K]
      have h12 : (exteriorWindowRatio c (U n)) ^ 2 * Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) ≤
          M ^ 2 * Real.log (4 + M ^ 2) :=
        mul_le_mul hρsq_le hlog4_le hlog4_pos.le (by positivity)
      have hlog4M_nn : 0 ≤ Real.log (4 + M ^ 2) := (Real.log_pos (by nlinarith)).le
      exact mul_le_mul h12 hll_pow_le (Real.rpow_nonneg hll_nn _) (by positivity)
    have hden_pos : 0 < (maxWindowRadius (U n) * jac (U n)) ^ 2 * (exteriorWindowRatio c (U n)) ^ 2 *
        Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) *
        (Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2))) ^ (2 : ℝ) := by
      have hll_pos : 0 < Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2)) := by
        have h1 : (1 : ℝ) < Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2) := by
          have ha : Real.log 16 ≤ Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2) :=
            Real.log_le_log (by norm_num) (by nlinarith)
          have hb : Real.log 16 = 4 * Real.log 2 := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
          have hc := Real.log_two_gt_d9; linarith
        exact Real.log_pos h1
      positivity
    rw [← mul_inv]
    apply inv_anti₀ hden_pos
    calc (maxWindowRadius (U n) * jac (U n)) ^ 2 * (exteriorWindowRatio c (U n)) ^ 2 *
          Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) *
          (Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2))) ^ (2 : ℝ)
        = (maxWindowRadius (U n) * jac (U n)) ^ 2 *
          ((exteriorWindowRatio c (U n)) ^ 2 * Real.log (4 + (exteriorWindowRatio c (U n)) ^ 2) *
            (Real.log (Real.log (16 + (exteriorWindowRatio c (U n)) ^ 2))) ^ (2 : ℝ)) := by ring
      _ ≤ (maxWindowRadius (U n) * jac (U n)) ^ 2 * K := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = K * (maxWindowRadius (U n) * jac (U n)) ^ 2 := by ring
  rw [hdiv, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hK_pos)).ne'] at hle
  exact top_unique hle

/-! ### Section 2: Cell 1 — Intrinsic Scale-Blowup Rate & Strict-Interior Deficit Separation -/

/-- Original Theorem 2A (Intrinsic Log-Free Scale Summability on Cell 1 `MacroscopicWindowPeer`):
Whenever `GlobalMacroWindowScaleSummable c` and `MacroscopicWindowPeer c` hold, there exists an
injective active subsequence `U ∘ φ` with `∑' j, ((maxWindowRadius (U (φ j)) * jac (U (φ j)))^2)⁻¹ ≠ ⊤`
and `maxWindowRadius (U (φ j)) * jac (U (φ j)) → ∞`. -/
public theorem macroscopicWindowPeer_injective_subseq_maxWindowRadius_summable
    {c : ℂ} (hglob : GlobalMacroWindowScaleSummable c) (hmac : MacroscopicWindowPeer c) :
    ∃ (U : ℕ → ↑components) (φ : ℕ → ℕ),
      StrictMono φ ∧ Function.Injective (U ∘ φ) ∧
      (∀ j, 0 < maxWindowRadius (U (φ j))) ∧
      (∀ j, dist c (central (U (φ j))).val < 4 * maxWindowRadius (U (φ j))) ∧
      (∑' j : ℕ, ENNReal.ofReal (((maxWindowRadius (U (φ j)) * jac (U (φ j))) ^ 2)⁻¹)) ≠ ⊤ := by
  rcases hmac with ⟨U, r, hwin, hr0, hper, hfreq⟩
  have hr1 : ∀ᶠ k in atTop, r k ≤ 1 := hr0.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hgood : ∃ᶠ k in atTop, Punctures.Shape.Window (U k) (r k) ∧ 0 < r k ∧ r k ≤ 1 ∧
      dist c (central (U k)).val < 4 * r k := by
    refine (hfreq.and_eventually (hwin.and hr1)).mono fun k ⟨⟨hrp, hd⟩, hw, h1⟩ => ⟨hw, hrp, h1, hd⟩
  have hex : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      Punctures.Shape.Window (U k) (r k) ∧ 0 < r k ∧ r k ≤ 1 ∧
      dist c (central (U k)).val < 4 * r k ∧
      ∀ m < N, period (U m) < period (U k) := by
    intro N
    let P : ℕ := (Finset.range N).sup (fun m => period (U m))
    have hper_gt : ∀ᶠ k in atTop, P < period (U k) :=
      hper.eventually (eventually_gt_atTop P)
    have hgeN : ∀ᶠ k in atTop, N ≤ k := eventually_ge_atTop N
    obtain ⟨k, ⟨hw, hrp, h1, hd⟩, hpk, hkN⟩ := (hgood.and_eventually (hper_gt.and hgeN)).exists
    refine ⟨k, hkN, hw, hrp, h1, hd, fun m hm => ?_⟩
    have hleP : period (U m) ≤ P := Finset.le_sup (f := fun m => period (U m)) (Finset.mem_range.mpr hm)
    omega
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0)) (fun _ prev => Classical.choose (hex (prev + 1)))
  have hφ_spec : ∀ j : ℕ,
      Punctures.Shape.Window (U (φ j)) (r (φ j)) ∧ 0 < r (φ j) ∧ r (φ j) ≤ 1 ∧
      dist c (central (U (φ j))).val < 4 * r (φ j) := by
    intro j
    cases j with
    | zero => exact ⟨(Classical.choose_spec (hex 0)).2.1, (Classical.choose_spec (hex 0)).2.2.1,
        (Classical.choose_spec (hex 0)).2.2.2.1, (Classical.choose_spec (hex 0)).2.2.2.2.1⟩
    | succ j => exact ⟨(Classical.choose_spec (hex (φ j + 1))).2.1,
        (Classical.choose_spec (hex (φ j + 1))).2.2.1,
        (Classical.choose_spec (hex (φ j + 1))).2.2.2.1,
        (Classical.choose_spec (hex (φ j + 1))).2.2.2.2.1⟩
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    have hge := (Classical.choose_spec (hex (φ j + 1))).1
    change φ j < Classical.choose (hex (φ j + 1))
    omega
  have hper_mono : StrictMono (fun j => period (U (φ j))) := strictMono_nat_of_lt_succ fun j => by
    have hlt := (Classical.choose_spec (hex (φ j + 1))).2.2.2.2.2 (φ j) (Nat.lt_succ_self _)
    exact hlt
  have hinj : Function.Injective (U ∘ φ) := fun i j hij => by
    apply hper_mono.injective
    change period ((U ∘ φ) i) = period ((U ∘ φ) j)
    rw [hij]
  have hRpos : ∀ j, 0 < maxWindowRadius (U (φ j)) := fun j =>
    lt_of_lt_of_le (hφ_spec j).2.1 (le_maxWindowRadius_of_window (hφ_spec j).1 (hφ_spec j).2.1 (hφ_spec j).2.2.1)
  have hdist : ∀ j, dist c (central (U (φ j))).val < 4 * maxWindowRadius (U (φ j)) := fun j => by
    have hle := le_maxWindowRadius_of_window (hφ_spec j).1 (hφ_spec j).2.1 (hφ_spec j).2.2.1
    linarith [(hφ_spec j).2.2.2]
  refine ⟨U, φ, hφ_mono, hinj, hRpos, hdist, ?_⟩
  refine ne_top_of_le_ne_top hglob ?_
  calc ∑' j : ℕ, ENNReal.ofReal (((maxWindowRadius (U (φ j)) * jac (U (φ j))) ^ 2)⁻¹)
      = ∑' j : ℕ,
          ({z : ℂ | 0 < maxWindowRadius (U (φ j)) ∧ dist z (central (U (φ j))).val < 4 * maxWindowRadius (U (φ j))}).indicator
            (fun (_ : ℂ) => ENNReal.ofReal (((maxWindowRadius (U (φ j)) * jac (U (φ j))) ^ 2)⁻¹)) c := by
        refine tsum_congr fun j => ?_
        have hmem : c ∈ {z : ℂ | 0 < maxWindowRadius (U (φ j)) ∧ dist z (central (U (φ j))).val < 4 * maxWindowRadius (U (φ j))} :=
          ⟨hRpos j, hdist j⟩
        exact (Set.indicator_of_mem hmem (fun (_ : ℂ) => ENNReal.ofReal (((maxWindowRadius (U (φ j)) * jac (U (φ j))) ^ 2)⁻¹))).symm
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun V => ({z : ℂ | 0 < maxWindowRadius V ∧ dist z (central V).val < 4 * maxWindowRadius V}).indicator
          (fun (_ : ℂ) => ENNReal.ofReal (((maxWindowRadius V * jac V) ^ 2)⁻¹)) c)

/-- Original Theorem 2B (Intrinsic Deficit Separation on `StrictInteriorMacroscopicWindowPeer`):
On `StrictInteriorMacroscopicWindowPeer c` with margin `ε > 0`, every active index with `r k ≤ 1`
satisfies `ε / (1 + ε) ≤ windowDeficit c (U k)`. -/
public theorem strictInteriorMacroscopicWindowPeer_deficit_lower_bound
    {c : ℂ} {ε : ℝ} (hε : 0 < ε) {U : ↑components} {r : ℝ}
    (hwin : Punctures.Shape.Window U r) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hdist : dist c (central U).val ≤ (4 / (1 + ε)) * r) :
    ε / (1 + ε) ≤ windowDeficit c U := by
  have hrle : r ≤ maxWindowRadius U := le_maxWindowRadius_of_window hwin hr0 hr1
  have hRpos : 0 < maxWindowRadius U := lt_of_lt_of_le hr0 hrle
  unfold windowDeficit
  have hdiv : dist c (central U).val / (4 * maxWindowRadius U) ≤ 1 / (1 + ε) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (4 / (1 + ε)) * r ≤ (4 / (1 + ε)) * maxWindowRadius U :=
      mul_le_mul_of_nonneg_left hrle (by positivity)
    have h2 : (4 / (1 + ε)) * maxWindowRadius U = 1 / (1 + ε) * (4 * maxWindowRadius U) := by ring
    linarith
  have hsub : 1 - 1 / (1 + ε) = ε / (1 + ε) := by
    field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
  linarith

/-! ### Section 3: Cell 3 — Score-Free Pure-Count Iterated-Log Zero-Area Elimination -/

/-- Score-free pure-count slow-log shell crowding in Cell 3: eliminates the score dependence from
`SlowLogShellCrowd` entirely, placing a pure divergence condition on the shell counts `m n`. -/
@[expose] public def PureCountSlowLogShellCrowd (c : ℂ) : Prop :=
  ∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
    ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
      let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
      (∀ n, 1 ≤ m n) ∧
      (∀ n, Function.Injective (fun i : Fin (m n) => V n i.castSucc)) ∧
      (∀ n (i : Fin (m n)),
        ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
          attracting ∩ {z : ℂ | r n / 4 < dist c z ∧ dist c z < 3 * r n}) ∧
      (∀ n, 1 / (4 * C₀) ≤ ∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹) ∧
      ∃ p : ℝ, 1 < p ∧ ¬Summable (fun n : ℕ =>
        ((m n : ℝ) * Real.log (4 + (m n : ℝ) ^ 2) *
          (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p)⁻¹)

/-- Original Theorem 3 (Unconditional Score-Free Pure-Count Cell 3 Elimination via Pigeonhole
Weight Splitting + `volume_subsetSlowLogShellCrowd_eq_zero`). -/
public theorem volume_pureCountSlowLogShellCrowd_eq_zero :
    volume {c : ℂ | c ∉ attracting ∧ PureCountSlowLogShellCrowd c} = 0 := by
  refine measure_mono_null ?_ volume_subsetSlowLogShellCrowd_eq_zero
  rintro c ⟨hout, C₀, r₀, hC₀, hr₀, m, V, hm1, hinj, hball, hlower, p, hp, hndiv⟩
  let S : ∀ n : ℕ, Finset (Fin (m n)) := fun n =>
    Finset.univ.filter fun i : Fin (m n) =>
      1 / (8 * C₀ * (m n : ℝ)) ≤ (Real.sqrt (score c (V n i.castSucc)))⁻¹
  have hS_lower : ∀ n, 1 / (8 * C₀) ≤ ∑ i ∈ S n, (Real.sqrt (score c (V n i.castSucc)))⁻¹ := by
    intro n
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm1 n)
    have hsplit : ∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹ =
        (∑ i ∈ S n, (Real.sqrt (score c (V n i.castSucc)))⁻¹) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m n) =>
          ¬(1 / (8 * C₀ * (m n : ℝ)) ≤ (Real.sqrt (score c (V n i.castSucc)))⁻¹)),
          (Real.sqrt (score c (V n i.castSucc)))⁻¹) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hlight : ∑ i ∈ Finset.univ.filter (fun i : Fin (m n) =>
          ¬(1 / (8 * C₀ * (m n : ℝ)) ≤ (Real.sqrt (score c (V n i.castSucc)))⁻¹)),
          (Real.sqrt (score c (V n i.castSucc)))⁻¹ ≤ 1 / (8 * C₀) := by
      calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (m n) =>
                ¬(1 / (8 * C₀ * (m n : ℝ)) ≤ (Real.sqrt (score c (V n i.castSucc)))⁻¹)),
                (1 / (8 * C₀ * (m n : ℝ))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hnot := (Finset.mem_filter.mp hi).2
            linarith
        _ ≤ ∑ _i : Fin (m n), (1 / (8 * C₀ * (m n : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (m n : ℝ) * (1 / (8 * C₀ * (m n : ℝ))) := by simp [nsmul_eq_mul]
        _ = 1 / (8 * C₀) := by field_simp [hm_pos.ne']
    have h14 : 1 / (4 * C₀) = 1 / (8 * C₀) + 1 / (8 * C₀) := by ring
    linarith [hlower n, hsplit, hlight, h14]
  refine ⟨hout, 1 / (8 * C₀), r₀, by positivity, hr₀, m, V, S, hinj, hball, hS_lower, p, hp, ?_⟩
  intro hsumm
  set K : ℝ := 64 * C₀ ^ 2
  have hK_ge : (64 : ℝ) ≤ K := by dsimp only [K]; nlinarith
  have hK_pos : 0 < K := by linarith
  set A₁ : ℝ := Real.log K / Real.log 5 + 1
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hA₁_pos : 0 < A₁ := by
    have : 0 < Real.log K := Real.log_pos (by linarith)
    dsimp only [A₁]; positivity
  set B₂ : ℝ := Real.log K / Real.log 17 + 1
  have hlog17_pos : 0 < Real.log 17 := Real.log_pos (by norm_num)
  have hB₂_ge1 : (1 : ℝ) ≤ B₂ := by
    have : 0 ≤ Real.log K := (Real.log_pos (by linarith)).le
    dsimp only [B₂]; linarith [div_nonneg this hlog17_pos.le]
  set A₂ : ℝ := Real.log B₂ + 1
  have hA₂_pos : 0 < A₂ := by
    have : 0 ≤ Real.log B₂ := Real.log_nonneg hB₂_ge1
    dsimp only [A₂]; linarith
  set C_tot : ℝ := A₁ * A₂ ^ p
  have hC_tot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  have hdom : ∀ n : ℕ,
      (C_tot * ((m n : ℝ) * Real.log (4 + (m n : ℝ) ^ 2) *
        (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p))⁻¹ ≤
      (∑ i ∈ S n, Real.log (4 + score c (V n i.castSucc)) *
        (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹ := by
    intro n
    have hm_ge1 : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm1 n
    have hmsq_ge1 : (1 : ℝ) ≤ (m n : ℝ) ^ 2 := by nlinarith
    have hS_ne : (S n).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h := hS_lower n; rw [hempty, Finset.sum_empty] at h
      linarith [show (0 : ℝ) < 1 / (8 * C₀) by positivity]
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
        have h3 := Real.log_two_gt_d9; linarith
      have hll : 0 < Real.log (Real.log (16 + score c (V n i.castSucc))) := Real.log_pos hlog16
      positivity
    apply inv_anti₀ hsum_pos
    have hterm_le : ∀ i ∈ S n,
        Real.log (4 + score c (V n i.castSucc)) *
          (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p ≤
        C_tot * (Real.log (4 + (m n : ℝ) ^ 2) *
          (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p) := by
      intro i hi
      have hfilt := (Finset.mem_filter.mp hi).2
      have hsc_pos : 0 < score c (V n i.castSucc) := by
        have hnotmem : c ∉ ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) := fun hmem => by
          apply hout; rw [← components_cover]
          exact mem_iUnion.mpr ⟨V n i.castSucc, (center_estimate _).1 hmem⟩
        rw [mem_ball, not_lt] at hnotmem
        have hjac := jac_pos (V n i.castSucc)
        have hmul : (1 : ℝ) / 4 ≤ dist c (central (V n i.castSucc)).val * jac (V n i.castSucc) := by
          have := mul_le_mul_of_nonneg_right hnotmem hjac.le
          rwa [show 1 / (4 * jac (V n i.castSucc)) * jac (V n i.castSucc) = 1 / 4 by field_simp [hjac.ne']] at this
        unfold score; nlinarith
      have hsc_le : score c (V n i.castSucc) ≤ K * (m n : ℝ) ^ 2 := by
        have hsq_pos : 0 < Real.sqrt (score c (V n i.castSucc)) := Real.sqrt_pos.mpr hsc_pos
        have hle1 : Real.sqrt (score c (V n i.castSucc)) ≤ 8 * C₀ * (m n : ℝ) := by
          have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (8 * C₀ * (m n : ℝ))) hfilt
          simpa [one_div, inv_inv] using hinv
        have hsq : score c (V n i.castSucc) ≤ (8 * C₀ * (m n : ℝ)) ^ 2 := by
          rw [← Real.sq_sqrt hsc_pos.le]
          exact pow_le_pow_left₀ hsq_pos.le hle1 2
        dsimp only [K]; linarith
      have hlog4_le : Real.log (4 + score c (V n i.castSucc)) ≤ A₁ * Real.log (4 + (m n : ℝ) ^ 2) := by
        have h1 : 4 + score c (V n i.castSucc) ≤ K * (4 + (m n : ℝ) ^ 2) := by nlinarith
        have h2 : Real.log (4 + score c (V n i.castSucc)) ≤ Real.log K + Real.log (4 + (m n : ℝ) ^ 2) := by
          calc Real.log (4 + score c (V n i.castSucc))
              ≤ Real.log (K * (4 + (m n : ℝ) ^ 2)) := Real.log_le_log (by linarith) h1
            _ = Real.log K + Real.log (4 + (m n : ℝ) ^ 2) := Real.log_mul hK_pos.ne' (by positivity)
        have hlog5_le : Real.log 5 ≤ Real.log (4 + (m n : ℝ) ^ 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        have h3 : Real.log K ≤ (Real.log K / Real.log 5) * Real.log (4 + (m n : ℝ) ^ 2) := by
          have : Real.log K = (Real.log K / Real.log 5) * Real.log 5 := by field_simp [hlog5_pos.ne']
          conv_lhs => rw [this]
          exact mul_le_mul_of_nonneg_left hlog5_le (div_nonneg (Real.log_pos (by linarith : (1 : ℝ) < K)).le hlog5_pos.le)
        dsimp only [A₁]; linarith
      have hll_le : Real.log (Real.log (16 + score c (V n i.castSucc))) ≤
          A₂ * Real.log (Real.log (16 + (m n : ℝ) ^ 2)) := by
        have h1 : 16 + score c (V n i.castSucc) ≤ K * (16 + (m n : ℝ) ^ 2) := by nlinarith
        have h2 : Real.log (16 + score c (V n i.castSucc)) ≤ Real.log K + Real.log (16 + (m n : ℝ) ^ 2) := by
          calc Real.log (16 + score c (V n i.castSucc))
              ≤ Real.log (K * (16 + (m n : ℝ) ^ 2)) := Real.log_le_log (by linarith) h1
            _ = Real.log K + Real.log (16 + (m n : ℝ) ^ 2) := Real.log_mul hK_pos.ne' (by positivity)
        have hlog17_le : Real.log 17 ≤ Real.log (16 + (m n : ℝ) ^ 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        have h3 : Real.log (16 + score c (V n i.castSucc)) ≤ B₂ * Real.log (16 + (m n : ℝ) ^ 2) := by
          have ha : Real.log K = (Real.log K / Real.log 17) * Real.log 17 := by field_simp [hlog17_pos.ne']
          have hb : Real.log K ≤ (Real.log K / Real.log 17) * Real.log (16 + (m n : ℝ) ^ 2) := by
            conv_lhs => rw [ha]
            exact mul_le_mul_of_nonneg_left hlog17_le (div_nonneg (Real.log_pos (by linarith : (1 : ℝ) < K)).le hlog17_pos.le)
          dsimp only [B₂]; linarith
        have hlog16_sc_pos : 0 < Real.log (16 + score c (V n i.castSucc)) := Real.log_pos (by linarith)
        have hlog16_m_pos : 0 < Real.log (16 + (m n : ℝ) ^ 2) := Real.log_pos (by linarith)
        have h4 : Real.log (Real.log (16 + score c (V n i.castSucc))) ≤
            Real.log B₂ + Real.log (Real.log (16 + (m n : ℝ) ^ 2)) := by
          calc Real.log (Real.log (16 + score c (V n i.castSucc)))
              ≤ Real.log (B₂ * Real.log (16 + (m n : ℝ) ^ 2)) := Real.log_le_log hlog16_sc_pos h3
            _ = Real.log B₂ + Real.log (Real.log (16 + (m n : ℝ) ^ 2)) :=
                Real.log_mul (by linarith) hlog16_m_pos.ne'
        have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (16 + (m n : ℝ) ^ 2)) := by
          have hexp : Real.exp 1 ≤ Real.log (16 + (m n : ℝ) ^ 2) := by
            have ha : Real.log 16 ≤ Real.log (16 + (m n : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by linarith)
            have hb : Real.log 16 = 4 * Real.log 2 := by
              rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
            have hc := Real.log_two_gt_d9; have hd := Real.exp_one_lt_d9; linarith
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (Real.log (16 + (m n : ℝ) ^ 2)) := Real.log_le_log (Real.exp_pos 1) hexp
        have hlogB_nn : 0 ≤ Real.log B₂ := Real.log_nonneg hB₂_ge1
        dsimp only [A₂]; nlinarith
      have hll_sc_nn : 0 ≤ Real.log (Real.log (16 + score c (V n i.castSucc))) := by
        have h1 : (1 : ℝ) < Real.log (16 + score c (V n i.castSucc)) := by
          have ha : Real.log 16 ≤ Real.log (16 + score c (V n i.castSucc)) := Real.log_le_log (by norm_num) (by linarith)
          have hb : Real.log 16 = 4 * Real.log 2 := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
          have hc := Real.log_two_gt_d9; linarith
        exact (Real.log_pos h1).le
      have hll_pow_le : (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p ≤
          A₂ ^ p * (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p := by
        rw [← Real.mul_rpow hA₂_pos.le (by
          have h1 : (1 : ℝ) < Real.log (16 + (m n : ℝ) ^ 2) := by
            have ha : Real.log 16 ≤ Real.log (16 + (m n : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by linarith)
            have hb : Real.log 16 = 4 * Real.log 2 := by
              rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
            have hc := Real.log_two_gt_d9; linarith
          exact (Real.log_pos h1).le)]
        exact Real.rpow_le_rpow hll_sc_nn hll_le (by linarith)
      have hlog4_m_nn : 0 ≤ Real.log (4 + (m n : ℝ) ^ 2) := (Real.log_pos (by linarith)).le
      have hmul := mul_le_mul hlog4_le hll_pow_le (by positivity) (by positivity)
      calc Real.log (4 + score c (V n i.castSucc)) *
            (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p
          ≤ A₁ * Real.log (4 + (m n : ℝ) ^ 2) *
            (A₂ ^ p * (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p) := hmul
        _ = C_tot * (Real.log (4 + (m n : ℝ) ^ 2) *
            (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p) := by dsimp only [C_tot]; ring
    calc ∑ i ∈ S n, Real.log (4 + score c (V n i.castSucc)) *
          (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p
        ≤ ∑ _i ∈ S n, C_tot * (Real.log (4 + (m n : ℝ) ^ 2) *
            (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p) := Finset.sum_le_sum hterm_le
      _ = ((S n).card : ℝ) * (C_tot * (Real.log (4 + (m n : ℝ) ^ 2) *
            (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p)) := by simp [nsmul_eq_mul]
      _ ≤ (m n : ℝ) * (C_tot * (Real.log (4 + (m n : ℝ) ^ 2) *
            (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p)) := by
          have hcard : ((S n).card : ℝ) ≤ (m n : ℝ) := by
            have h : (S n).card ≤ (Finset.univ : Finset (Fin (m n))).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            simpa using (Nat.cast_le (α := ℝ)).mpr h
          have hlog4_m_nn : 0 ≤ Real.log (4 + (m n : ℝ) ^ 2) := (Real.log_pos (by linarith)).le
          have hll_m_nn : 0 ≤ Real.log (Real.log (16 + (m n : ℝ) ^ 2)) := by
            have h1 : (1 : ℝ) < Real.log (16 + (m n : ℝ) ^ 2) := by
              have ha : Real.log 16 ≤ Real.log (16 + (m n : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by linarith)
              have hb : Real.log 16 = 4 * Real.log 2 := by
                rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
              have hc := Real.log_two_gt_d9; linarith
            exact (Real.log_pos h1).le
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_tot * ((m n : ℝ) * Real.log (4 + (m n : ℝ) ^ 2) *
            (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p) := by ring
  have hsumm_scaled : Summable (fun n : ℕ =>
      (C_tot * ((m n : ℝ) * Real.log (4 + (m n : ℝ) ^ 2) *
        (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p))⁻¹) :=
    Summable.of_nonneg_of_le (fun n => by
      have hm_ge1 : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm1 n
      have hlog4_m_nn : 0 ≤ Real.log (4 + (m n : ℝ) ^ 2) := (Real.log_pos (by nlinarith)).le
      have hll_m_nn : 0 ≤ Real.log (Real.log (16 + (m n : ℝ) ^ 2)) := by
        have h1 : (1 : ℝ) < Real.log (16 + (m n : ℝ) ^ 2) := by
          have ha : Real.log 16 ≤ Real.log (16 + (m n : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by nlinarith)
          have hb : Real.log 16 = 4 * Real.log 2 := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
          have hc := Real.log_two_gt_d9; linarith
        exact (Real.log_pos h1).le
      positivity) hdom hsumm
  have hsumm_m : Summable (fun n : ℕ =>
      ((m n : ℝ) * Real.log (4 + (m n : ℝ) ^ 2) *
        (Real.log (Real.log (16 + (m n : ℝ) ^ 2))) ^ p)⁻¹) :=
    (hsumm_scaled.mul_left C_tot).congr fun n => by
      rw [mul_inv]; field_simp [hC_tot_pos.ne']
  exact hndiv hsumm_m

/-! ### Section 4: Cell 4 (`Periods.hidden`) Pointwise Score Summability & Updated 5-Fold Reduction -/

/-- Original Theorem 4A (Pointwise Log-Free Global Score Summability on `Periods.hidden`):
For EVERY `c ∈ Periods.hidden` (pointwise, zero null set, zero log factor),
`∑' U : ↑components, ENNReal.ofReal ((score c U)⁻¹) ≠ ⊤`. -/
public theorem hidden_pointwise_score_tsum_ne_top {c : ℂ} (hh : c ∈ Periods.hidden) :
    (∑' U : ↑components, ENNReal.ofReal ((score c U)⁻¹)) ≠ ⊤ := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hdist_ge : ∀ U : ↑components, Metric.infDist c Mᶜ ≤ dist c (central U).val := hmax.2.2.2
  have hbound : ∀ U : ↑components,
      ENNReal.ofReal ((score c U)⁻¹) ≤
        ENNReal.ofReal ((Real.pi * (Metric.infDist c Mᶜ) ^ 2)⁻¹) * volume U.val := fun U => by
    have hjac : 0 < jac U := jac_pos U
    calc ENNReal.ofReal ((score c U)⁻¹)
        ≤ ENNReal.ofReal (((Metric.infDist c Mᶜ * jac U) ^ 2)⁻¹) := by
          apply ENNReal.ofReal_le_ofReal
          apply inv_anti₀ (by positivity)
          unfold score
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hdist_ge U) hjac.le) 2
      _ = ENNReal.ofReal ((Real.pi * (Metric.infDist c Mᶜ) ^ 2)⁻¹) *
            ENNReal.ofReal (Real.pi / (jac U) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [Real.pi_pos.ne', hR₀.ne', hjac.ne']
      _ ≤ ENNReal.ofReal ((Real.pi * (Metric.infDist c Mᶜ) ^ 2)⁻¹) * volume U.val :=
          mul_le_mul_right (pi_div_jac_sq_le_volume' U) _
  have hlt : (∑' U : ↑components, ENNReal.ofReal ((score c U)⁻¹)) < ⊤ :=
    calc ∑' U : ↑components, ENNReal.ofReal ((score c U)⁻¹)
      ≤ ∑' U : ↑components, ENNReal.ofReal ((Real.pi * (Metric.infDist c Mᶜ) ^ 2)⁻¹) * volume U.val :=
        ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal ((Real.pi * (Metric.infDist c Mᶜ) ^ 2)⁻¹) * ∑' U : ↑components, volume U.val :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((Real.pi * (Metric.infDist c Mᶜ) ^ 2)⁻¹) * volume attracting := by
        rw [component_sum]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_attracting_lt_top''
  exact hlt.ne

/-- Original Theorem 4B (Updated 5-Fold Open-Cell Reduction with Global Exterior Window-Ratio
Summability alongside Global Iterated-Log Score, Window-Scale, and Deficit Summability). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_exterior_ratio_cells :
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
        GlobalBoundaryHuggingDeficitSummable c ∧
        GlobalExteriorWindowRatioSummable c} = 0 ∧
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
        GlobalBoundaryHuggingDeficitSummable c ∧
        GlobalExteriorWindowRatioSummable c} = 0 ∧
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
        GlobalBoundaryHuggingDeficitSummable c ∧
        GlobalExteriorWindowRatioSummable c} = 0 ∧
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
        GlobalBoundaryHuggingDeficitSummable c ∧
        GlobalExteriorWindowRatioSummable c} = 0 ∧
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
        GlobalBoundaryHuggingDeficitSummable c ∧
        GlobalExteriorWindowRatioSummable c} = 0 := by
  have hdrop : ∀ S : Set ℂ,
      volume S = 0 ↔
        volume (S ∩ {c : ℂ | GlobalExteriorWindowRatioSummable c}) = 0 := fun S => by
    constructor
    · intro hS; exact measure_mono_null Set.inter_subset_left hS
    · intro hI
      have hsub : S ⊆ (S ∩ {c : ℂ | GlobalExteriorWindowRatioSummable c}) ∪
          {c : ℂ | ¬GlobalExteriorWindowRatioSummable c} := by
        intro c hc
        by_cases h1 : GlobalExteriorWindowRatioSummable c
        · exact Or.inl ⟨hc, h1⟩
        · exact Or.inr h1
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff]
      exact ⟨hI, volume_not_globalExteriorWindowRatioSummable⟩
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_window_deficit_cells]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  · rw [hdrop]; refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

end MandelbrotArea.QuadTransferKoebeExteriorRatioPureCountCellBridge
