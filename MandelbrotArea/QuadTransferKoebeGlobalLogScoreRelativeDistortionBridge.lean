module

public import MandelbrotArea.QuadTransferKoebeOptimalSublevelGenericCoverageZetaSaddleBridge
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pass 182: Unconditional Scale-Free Relative-Distortion Zero-Area Theorem & Sharp Global Log-Power Score Summability across All 5 Open Cells

1. Theorem 1 (relative_distortion_tsum_ne_top_ae, relative_distortion_zero_area,
   ball_relative_distortion_zero_area):
   Unconditional scale-free relative-distortion zero-area theorem on
   MandelbrotArea.Periods.components via Tonelli's theorem (zero shrinking, zero tree
   nesting, zero container disjointness, zero holomorphicity).
2. Theorem 2 (ae_global_log_score_summable, volume_not_attracting_not_globalLogScoreSummable):
   Pure dyadic-annuli + Tonelli proof that for almost every c ∉ attracting (hence a.e. across
   all 5 open cells), for EVERY p > 1 simultaneously, the global sum over ALL hyperbolic
   components converges: ∑' U : ↑components, ofReal ((score c U * (Real.log (4 + score c U))^p)⁻¹) ≠ ⊤.
   Strictly stronger than ¬Ample c.
3. Theorem 3 (globalLogScoreSummable_injective_summable,
   globalLogScoreSummable_shell_cauchy_schwarz_summable):
   Real Summable corollaries on every injective component sequence and quantitative Cauchy-Schwarz
   narrowing on pairwise-disjoint geometric-shell crowding families (Cell 3).
4. Theorem 4 (volume_infiniteReturns_eq_zero_iff_fivefold_global_log_score_cells):
   Upgrades Pass 181's exact 5-cell equivalence by intersecting ALL 5 open cells with
   GlobalLogScoreSummable c.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.QuadTransferKoebeGlobalLogScoreRelativeDistortionBridge
noncomputable section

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

private lemma volume_attracting_lt_top : volume attracting < ⊤ :=
  lt_of_le_of_lt (measure_mono all_subset) Interior.finite_M.lt_top

public theorem relative_distortion_tsum_ne_top_ae
    {K : ↑components → Set ℂ} {w : ↑components → ℝ≥0∞}
    (hmeas : ∀ U, MeasurableSet (K U))
    (hbound : ∀ U, w U * volume (K U) ≤ volume U.val) :
    ∀ᵐ c ∂volume, (∑' U : ↑components, (K U).indicator (fun _ => w U) c) ≠ ⊤ := by
  have hint : ∫⁻ c, (∑' U : ↑components, (K U).indicator (fun _ => w U) c) ∂volume < ⊤ := by
    rw [lintegral_tsum (fun U => (measurable_const.indicator (hmeas U)).aemeasurable)]
    refine lt_of_le_of_lt ?_ volume_attracting_lt_top
    rw [← component_sum]
    refine ENNReal.tsum_le_tsum fun U => ?_
    rw [lintegral_indicator (hmeas U), setLIntegral_const]
    exact hbound U
  exact (ae_lt_top (Measurable.tsum fun U => measurable_const.indicator (hmeas U)) hint.ne)
    |>.mono fun _ h => h.ne

public theorem relative_distortion_zero_area
    {K : ↑components → Set ℂ} {C : ↑components → ℝ}
    (hmeas : ∀ U, MeasurableSet (K U))
    (hCpos : ∀ U, 0 < C U)
    (hbound : ∀ U, volume (K U) ≤ ENNReal.ofReal (C U) * volume U.val) :
    volume {c : ℂ | ∃ U : ℕ → ↑components, Function.Injective U ∧
      (∀ n, c ∈ K (U n)) ∧ (∑' n : ℕ, ENNReal.ofReal ((C (U n))⁻¹)) = ⊤} = 0 := by
  have hae := relative_distortion_tsum_ne_top_ae (w := fun U => ENNReal.ofReal ((C U)⁻¹)) hmeas
    fun U => by
      have h1 : ENNReal.ofReal ((C U)⁻¹) * volume (K U) ≤
          ENNReal.ofReal ((C U)⁻¹) * (ENNReal.ofReal (C U) * volume U.val) :=
        mul_le_mul_right (hbound U) _
      refine h1.trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hCpos U).le),
        inv_mul_cancel₀ (hCpos U).ne', ENNReal.ofReal_one, one_mul]
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with c hc hmem
  obtain ⟨U, hinj, hhit, hdiv⟩ := hmem
  apply hc
  have hle : (∑' n : ℕ, ENNReal.ofReal ((C (U n))⁻¹)) ≤
      ∑' V : ↑components, (K V).indicator (fun _ => ENNReal.ofReal ((C V)⁻¹)) c := by
    calc (∑' n : ℕ, ENNReal.ofReal ((C (U n))⁻¹))
        = ∑' n : ℕ, (K (U n)).indicator (fun _ => ENNReal.ofReal ((C (U n))⁻¹)) c := by
          refine tsum_congr fun n => ?_
          rw [indicator_of_mem (hhit n)]
      _ ≤ ∑' V : ↑components, (K V).indicator (fun _ => ENNReal.ofReal ((C V)⁻¹)) c :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj (fun V => (K V).indicator (fun _ => ENNReal.ofReal ((C V)⁻¹)) c)
  rw [hdiv] at hle
  exact top_unique hle

public theorem ball_relative_distortion_zero_area
    {R : ↑components → ℝ} (hRpos : ∀ U, 0 < R U) :
    volume {c : ℂ | ∃ U : ℕ → ↑components, Function.Injective U ∧
      (∀ n, dist c (central (U n)).val < R (U n)) ∧
      (∑' n : ℕ, ENNReal.ofReal (((R (U n) * jac (U n)) ^ 2)⁻¹)) = ⊤} = 0 := by
  refine relative_distortion_zero_area
    (K := fun U => ball (central U).val (R U))
    (C := fun U => (R U * jac U) ^ 2)
    (fun _ => measurableSet_ball)
    (fun U => sq_pos_of_pos (mul_pos (hRpos U) (jac_pos U)))
    (fun U => ?_)
  rw [Complex.volume_ball]
  have hfin : volume U.val ≠ ⊤ := measure_ne_top_of_subset (component_sub U) Interior.finite_M
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
    ← ENNReal.ofReal_mul (sq_nonneg _),
    show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π from by rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
    ← ENNReal.ofReal_pow (hRpos U).le, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hce : π ≤ jac U ^ 2 * volume.real U.val := (center_estimate U).2
  have h1 := mul_le_mul_of_nonneg_left hce (sq_nonneg (R U))
  linarith [show (R U * jac U) ^ 2 * volume.real U.val = R U ^ 2 * (jac U ^ 2 * volume.real U.val) by ring]

@[expose] public def GlobalLogScoreSummable (c : ℂ) : Prop :=
  ∀ p : ℝ, 1 < p →
    (∑' U : ↑components,
      ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹)) ≠ ⊤

private lemma one_div_sixteen_le_score_of_not_attracting {c : ℂ} (hout : c ∉ attracting)
    (U : ↑components) :
    (1 : ℝ) / 16 ≤ score c U := by
  have hnotmem : c ∉ ball (central U).val (1 / (4 * jac U)) := by
    intro hmem
    have hU : c ∈ U.val := (center_estimate U).1 hmem
    have hattr : c ∈ attracting := by
      rw [← components_cover]
      exact mem_iUnion.mpr ⟨U, hU⟩
    exact hout hattr
  rw [mem_ball] at hnotmem
  push Not at hnotmem
  have hjac : 0 < jac U := jac_pos U
  have h1 : (1 : ℝ) / 4 ≤ dist c (central U).val * jac U := by
    have := mul_le_mul_of_nonneg_right hnotmem hjac.le
    have hcancel : 1 / (4 * jac U) * jac U = 1 / 4 := by field_simp
    linarith
  have h2 : ((1 : ℝ) / 4) ^ 2 ≤ (dist c (central U).val * jac U) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h1 2
  simpa only [score, show ((1 : ℝ) / 4) ^ 2 = 1 / 16 by norm_num] using h2

private lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have hexp : Real.exp 1 < 4 := by
    have h := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_lower_on_dyadic (m : ℕ) {s : ℝ} (hs : (2 : ℝ) ^ m / 16 ≤ s) :
    (Real.log 2 / 6) * ((m : ℝ) + 1) ≤ Real.log (4 + s) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hm : m ≤ 5
  · have hm1 : (m : ℝ) + 1 ≤ 6 := by exact_mod_cast (show m + 1 ≤ 6 by omega)
    have h4 : (4 : ℝ) ≤ 4 + s := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ m / 16 := by positivity
      linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    calc (Real.log 2 / 6) * ((m : ℝ) + 1)
        ≤ (Real.log 2 / 6) * 6 := by nlinarith
      _ = Real.log 2 := by ring
      _ ≤ 2 * Real.log 2 := by linarith
      _ = Real.log 4 := hlog4.symm
      _ ≤ Real.log (4 + s) := Real.log_le_log (by norm_num) h4
  · push Not at hm
    have hpow : (2 : ℝ) ^ (m - 4) ≤ 4 + s := by
      have h1 : (2 : ℝ) ^ m / 16 = (2 : ℝ) ^ (m - 4) := by
        have hsplit : m = (m - 4) + 4 := by omega
        conv_lhs => rw [hsplit, pow_add]
        norm_num
      linarith
    have hlog_pow : ((m - 4 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (4 + s) := by
      calc ((m - 4 : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (m - 4)) := (Real.log_pow 2 (m - 4)).symm
        _ ≤ Real.log (4 + s) := Real.log_le_log (by positivity) hpow
    have hlin : (m : ℝ) + 1 ≤ 6 * ((m - 4 : ℕ) : ℝ) := by
      have hnat : m + 1 ≤ 6 * (m - 4) := by omega
      exact_mod_cast hnat
    have hdiv : ((m : ℝ) + 1) / 6 ≤ ((m - 4 : ℕ) : ℝ) := by linarith
    calc (Real.log 2 / 6) * ((m : ℝ) + 1)
        = (((m : ℝ) + 1) / 6) * Real.log 2 := by ring
      _ ≤ ((m - 4 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hdiv hlog2_pos.le
      _ ≤ Real.log (4 + s) := hlog_pow

private lemma score_measurable (U : ↑components) : Measurable (fun c : ℂ => score c U) := by
  unfold score
  exact (((continuous_id.dist continuous_const).mul continuous_const).pow 2).measurable

private lemma dyadic_shell_lintegral_bound {p : ℝ} (hp : 1 < p) (U : ↑components) :
    ∫⁻ c in attractingᶜ,
      ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹) ∂volume ≤
      ENNReal.ofReal (2 * (6 / Real.log 2) ^ p * ∑' m : ℕ, ((m : ℝ) + 1) ^ (-p)) * volume U.val := by
  let A : ℕ → Set ℂ := fun m =>
    {c : ℂ | (2 : ℝ) ^ m / 16 ≤ score c U ∧ score c U < (2 : ℝ) ^ (m + 1) / 16}
  have hcover : attractingᶜ ⊆ ⋃ m : ℕ, A m := by
    intro c hc
    have hge : (1 : ℝ) / 16 ≤ score c U := one_div_sixteen_le_score_of_not_attracting hc U
    have hex : ∃ m : ℕ, 16 * score c U < (2 : ℝ) ^ (m + 1) := by
      obtain ⟨m, hm⟩ := exists_nat_gt (16 * score c U)
      refine ⟨m, hm.trans ?_⟩
      have hnat : m < 2 ^ (m + 1) := by
        have := Nat.lt_two_pow_self (n := m)
        have : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
      exact_mod_cast hnat
    let m := Nat.find hex
    have hlt : 16 * score c U < (2 : ℝ) ^ (m + 1) := Nat.find_spec hex
    have hlow : (2 : ℝ) ^ m ≤ 16 * score c U := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0, pow_zero]
        linarith
      · have hmin := Nat.find_min hex (Nat.sub_lt hmpos Nat.one_pos)
        push Not at hmin
        rwa [Nat.sub_add_cancel hmpos] at hmin
    exact mem_iUnion.mpr ⟨m, by constructor <;> linarith⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_real : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-p)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have h2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
      h1.comp_injective Nat.succ_injective
    refine h2.congr fun m => ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
  have hpiece : ∀ m : ℕ,
      ∫⁻ c in A m, ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹) ∂volume ≤
        ENNReal.ofReal (2 * (6 / Real.log 2) ^ p * ((m : ℝ) + 1) ^ (-p)) * volume U.val := by
    intro m
    have hvol : volume (A m) ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1) / 16) * volume U.val := by
      have hsub : A m ⊆ closedBall (central U).val (Real.sqrt ((2 : ℝ) ^ (m + 1) / 16) / jac U) := by
        intro c hc
        rw [mem_closedBall, le_div_iff₀ (jac_pos U)]
        exact Real.le_sqrt_of_sq_le hc.2.le
      refine (measure_mono hsub).trans ?_
      rw [Complex.volume_closedBall]
      have hfin : volume U.val ≠ ⊤ := measure_ne_top_of_subset (component_sub U) Interior.finite_M
      rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
        ← ENNReal.ofReal_mul (by positivity),
        show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π from by rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
        ← ENNReal.ofReal_pow (div_nonneg (Real.sqrt_nonneg _) (jac_pos U).le), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (Real.sqrt ((2 : ℝ) ^ (m + 1) / 16) / jac U) ^ 2 =
          ((2 : ℝ) ^ (m + 1) / 16) / jac U ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [hsq]
      have hce : π ≤ jac U ^ 2 * volume.real U.val := (center_estimate U).2
      have hjac2 : 0 < jac U ^ 2 := sq_pos_of_pos (jac_pos U)
      rw [div_mul_eq_mul_div, div_le_iff₀ hjac2]
      have h1 := mul_le_mul_of_nonneg_left hce (show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) / 16 by positivity)
      linarith
    have hpt : ∀ c ∈ A m,
        ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹) ≤
          ENNReal.ofReal ((16 / (2 : ℝ) ^ m) * (6 / Real.log 2) ^ p * ((m : ℝ) + 1) ^ (-p)) := by
      intro c hc
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_lb : (Real.log 2 / 6) * ((m : ℝ) + 1) ≤ Real.log (4 + score c U) :=
        log_lower_on_dyadic m hc.1
      have hlog_pos : 0 < (Real.log 2 / 6) * ((m : ℝ) + 1) := by positivity
      have hpow_lb : ((Real.log 2 / 6) * ((m : ℝ) + 1)) ^ p ≤ (Real.log (4 + score c U)) ^ p :=
        Real.rpow_le_rpow hlog_pos.le hlog_lb (by linarith)
      have hprod_lb : ((2 : ℝ) ^ m / 16) * (((Real.log 2 / 6) * ((m : ℝ) + 1)) ^ p) ≤
          score c U * (Real.log (4 + score c U)) ^ p :=
        mul_le_mul hc.1 hpow_lb (by positivity) (le_trans (by positivity) hc.1)
      have hinv := inv_anti₀ (by positivity) hprod_lb
      refine hinv.trans_eq ?_
      rw [mul_inv, inv_div, Real.mul_rpow (by positivity) (by positivity), mul_inv,
        ← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_neg (by positivity), mul_assoc]
    calc ∫⁻ c in A m, ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹) ∂volume
        ≤ ∫⁻ _ in A m,
            ENNReal.ofReal ((16 / (2 : ℝ) ^ m) * (6 / Real.log 2) ^ p * ((m : ℝ) + 1) ^ (-p)) ∂volume :=
          setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
      _ = ENNReal.ofReal ((16 / (2 : ℝ) ^ m) * (6 / Real.log 2) ^ p * ((m : ℝ) + 1) ^ (-p)) *
            volume (A m) := setLIntegral_const (A m) _
      _ ≤ ENNReal.ofReal ((16 / (2 : ℝ) ^ m) * (6 / Real.log 2) ^ p * ((m : ℝ) + 1) ^ (-p)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (m + 1) / 16) * volume U.val) :=
          mul_le_mul_right hvol _
      _ = ENNReal.ofReal (2 * (6 / Real.log 2) ^ p * ((m : ℝ) + 1) ^ (-p)) * volume U.val := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [pow_succ]
          field_simp
  calc ∫⁻ c in attractingᶜ,
        ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹) ∂volume
      ≤ ∫⁻ c in ⋃ m : ℕ, A m,
          ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹) ∂volume :=
        lintegral_mono_set hcover
    _ ≤ ∑' m : ℕ, ∫⁻ c in A m,
          ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹) ∂volume :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (2 * (6 / Real.log 2) ^ p * ((m : ℝ) + 1) ^ (-p)) * volume U.val :=
        ENNReal.tsum_le_tsum hpiece
    _ = (∑' m : ℕ, ENNReal.ofReal (2 * (6 / Real.log 2) ^ p * ((m : ℝ) + 1) ^ (-p))) * volume U.val :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (2 * (6 / Real.log 2) ^ p * ∑' m : ℕ, ((m : ℝ) + 1) ^ (-p)) * volume U.val := by
        congr 1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum_real.mul_left _),
          tsum_mul_left]

public theorem ae_global_log_score_summable :
    ∀ᵐ c ∂volume, c ∉ attracting → GlobalLogScoreSummable c := by
  have hfixed : ∀ k : ℕ,
      ∀ᵐ c ∂volume, c ∉ attracting →
        (∑' U : ↑components,
          ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ (1 + ((k : ℝ) + 1)⁻¹))⁻¹)) ≠ ⊤ := by
    intro k
    have hp : (1 : ℝ) < 1 + ((k : ℝ) + 1)⁻¹ := by
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hmeas_attr : MeasurableSet attractingᶜ := by
      rw [← components_cover]
      exact (MeasurableSet.iUnion fun U => (component_open U.property).measurableSet).compl
    have hint : ∫⁻ c in attractingᶜ,
        (∑' U : ↑components,
          ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ (1 + ((k : ℝ) + 1)⁻¹))⁻¹)) ∂volume < ⊤ := by
      have hmeasU : ∀ U : ↑components,
          Measurable (fun c : ℂ =>
            ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ (1 + ((k : ℝ) + 1)⁻¹))⁻¹)) := fun U =>
        ENNReal.measurable_ofReal.comp
          (((score_measurable U).mul
            (((Real.measurable_log.comp (measurable_const.add (score_measurable U))).pow_const _))).inv)
      rw [lintegral_tsum (fun U => (hmeasU U).aemeasurable)]
      calc ∑' U : ↑components, ∫⁻ c in attractingᶜ,
            ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ (1 + ((k : ℝ) + 1)⁻¹))⁻¹) ∂volume
          ≤ ∑' U : ↑components,
              ENNReal.ofReal (2 * (6 / Real.log 2) ^ (1 + ((k : ℝ) + 1)⁻¹) *
                ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(1 + ((k : ℝ) + 1)⁻¹))) * volume U.val :=
            ENNReal.tsum_le_tsum fun U => dyadic_shell_lintegral_bound hp U
        _ = ENNReal.ofReal (2 * (6 / Real.log 2) ^ (1 + ((k : ℝ) + 1)⁻¹) *
              ∑' m : ℕ, ((m : ℝ) + 1) ^ (-(1 + ((k : ℝ) + 1)⁻¹))) * volume attracting := by
            rw [ENNReal.tsum_mul_left, component_sum]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_attracting_lt_top
    have hae_res := ae_lt_top
      (Measurable.tsum fun U =>
        ENNReal.measurable_ofReal.comp
          (((score_measurable U).mul
            (((Real.measurable_log.comp (measurable_const.add (score_measurable U))).pow_const _))).inv))
      hint.ne
    rw [ae_restrict_iff' hmeas_attr] at hae_res
    exact hae_res.mono fun c hc hout => (hc hout).ne
  filter_upwards [ae_all_iff.mpr hfixed] with c hc hout p hp
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
  have hpk : 1 + ((k : ℝ) + 1)⁻¹ ≤ p := by
    rw [one_div] at hk
    linarith
  have hle : (∑' U : ↑components,
      ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹)) ≤
      ∑' U : ↑components,
        ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ (1 + ((k : ℝ) + 1)⁻¹))⁻¹) := by
    refine ENNReal.tsum_le_tsum fun U => ENNReal.ofReal_le_ofReal ?_
    have hs_pos : 0 < score c U :=
      lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_score_of_not_attracting hout U)
    have hlog_ge : (1 : ℝ) ≤ Real.log (4 + score c U) :=
      le_trans log_four_gt_one.le (Real.log_le_log (by norm_num) (by linarith))
    have hpow : (Real.log (4 + score c U)) ^ (1 + ((k : ℝ) + 1)⁻¹) ≤
        (Real.log (4 + score c U)) ^ p :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge hpk
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hs_pos.le)
  exact ne_top_of_le_ne_top (hc k hout) hle

public theorem volume_not_attracting_not_globalLogScoreSummable :
    volume {c : ℂ | c ∉ attracting ∧ ¬GlobalLogScoreSummable c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_global_log_score_summable] with c hc h
  exact h.2 (hc h.1)

public theorem globalLogScoreSummable_injective_summable {c : ℂ}
    (hout : c ∉ attracting) (hglob : GlobalLogScoreSummable c)
    {U : ℕ → ↑components} (hinj : Function.Injective U) {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ => (score c (U k) * (Real.log (4 + score c (U k))) ^ p)⁻¹) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ (score c (U k) * (Real.log (4 + score c (U k))) ^ p)⁻¹ := fun k => by
    have hs : 0 < score c (U k) :=
      lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_score_of_not_attracting hout (U k))
    have hl : 0 < Real.log (4 + score c (U k)) :=
      lt_of_lt_of_le (by norm_num) (le_trans log_four_gt_one.le (Real.log_le_log (by norm_num) (by linarith)))
    positivity
  have hle : (∑' k : ℕ, ENNReal.ofReal ((score c (U k) * (Real.log (4 + score c (U k))) ^ p)⁻¹)) ≤
      ∑' V : ↑components, ENNReal.ofReal ((score c V * (Real.log (4 + score c V)) ^ p)⁻¹) :=
    ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun V => ENNReal.ofReal ((score c V * (Real.log (4 + score c V)) ^ p)⁻¹))
  have hne : (∑' k : ℕ, ENNReal.ofReal ((score c (U k) * (Real.log (4 + score c (U k))) ^ p)⁻¹)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hglob p hp) hle
  exact (ENNReal.summable_toReal hne).congr fun k => ENNReal.toReal_ofReal (hnonneg k)

public theorem globalLogScoreSummable_shell_cauchy_schwarz_summable {c : ℂ}
    (hout : c ∉ attracting) (hglob : GlobalLogScoreSummable c)
    {m : ℕ → ℕ} {V : ∀ n : ℕ, Fin (m n) → ↑components}
    (hinj : Function.Injective (fun x : Σ n : ℕ, Fin (m n) => V x.1 x.2))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlower : ∀ n : ℕ, c₀ ≤ ∑ i : Fin (m n), (Real.sqrt (score c (V n i)))⁻¹)
    {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => (∑ i : Fin (m n), (Real.log (4 + score c (V n i))) ^ p)⁻¹) := by
  have hnonneg : ∀ x : Σ n : ℕ, Fin (m n),
      0 ≤ (score c (V x.1 x.2) * (Real.log (4 + score c (V x.1 x.2))) ^ p)⁻¹ := fun x => by
    have hs : 0 < score c (V x.1 x.2) :=
      lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_score_of_not_attracting hout (V x.1 x.2))
    have hl : 0 < Real.log (4 + score c (V x.1 x.2)) :=
      lt_of_lt_of_le (by norm_num) (le_trans log_four_gt_one.le (Real.log_le_log (by norm_num) (by linarith)))
    positivity
  have hshell_ne : (∑' n : ℕ, ENNReal.ofReal
      (∑ i : Fin (m n), (score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹)) ≠ ⊤ := by
    have hle : (∑' x : Σ n : ℕ, Fin (m n),
        ENNReal.ofReal ((score c (V x.1 x.2) * (Real.log (4 + score c (V x.1 x.2))) ^ p)⁻¹)) ≤
        ∑' U : ↑components, ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun U => ENNReal.ofReal ((score c U * (Real.log (4 + score c U)) ^ p)⁻¹))
    have hne : (∑' x : Σ n : ℕ, Fin (m n),
        ENNReal.ofReal ((score c (V x.1 x.2) * (Real.log (4 + score c (V x.1 x.2))) ^ p)⁻¹)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hglob p hp) hle
    have heq : (∑' n : ℕ, ENNReal.ofReal
        (∑ i : Fin (m n), (score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹)) =
        ∑' x : Σ n : ℕ, Fin (m n),
          ENNReal.ofReal ((score c (V x.1 x.2) * (Real.log (4 + score c (V x.1 x.2))) ^ p)⁻¹) := by
      rw [ENNReal.tsum_sigma (f := fun n (i : Fin (m n)) => ENNReal.ofReal ((score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹))]
      refine tsum_congr fun n => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg ⟨n, i⟩), tsum_fintype]
    rw [heq]
    exact hne
  have hshell : Summable (fun n : ℕ =>
      ∑ i : Fin (m n), (score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹) :=
    (ENNReal.summable_toReal hshell_ne).congr fun n =>
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hnonneg ⟨n, i⟩)
  have hbound : ∀ n : ℕ,
      (∑ i : Fin (m n), (Real.log (4 + score c (V n i))) ^ p)⁻¹ ≤
        c₀⁻¹ ^ 2 * (∑ i : Fin (m n), (score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹) := by
    intro n
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m n)))
      (fun i => Real.sqrt ((Real.log (4 + score c (V n i))) ^ p))
      (fun i => Real.sqrt ((score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹))
    have hprod_eq : ∀ i : Fin (m n),
        Real.sqrt ((Real.log (4 + score c (V n i))) ^ p) *
          Real.sqrt ((score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹) =
        (Real.sqrt (score c (V n i)))⁻¹ := by
      intro i
      have hs : 0 < score c (V n i) :=
        lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_score_of_not_attracting hout (V n i))
      have hl : 0 < Real.log (4 + score c (V n i)) :=
        lt_of_lt_of_le (by norm_num) (le_trans log_four_gt_one.le (Real.log_le_log (by norm_num) (by linarith)))
      have hlp : 0 < (Real.log (4 + score c (V n i))) ^ p := Real.rpow_pos_of_pos hl p
      rw [← Real.sqrt_mul hlp.le, mul_inv, mul_left_comm, mul_inv_cancel₀ hlp.ne', mul_one,
        Real.sqrt_inv]
    have hsq1 : ∀ i : Fin (m n),
        Real.sqrt ((Real.log (4 + score c (V n i))) ^ p) ^ 2 = (Real.log (4 + score c (V n i))) ^ p := by
      intro i
      have hs : 0 < score c (V n i) :=
        lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_score_of_not_attracting hout (V n i))
      have hl : 0 < Real.log (4 + score c (V n i)) :=
        lt_of_lt_of_le (by norm_num) (le_trans log_four_gt_one.le (Real.log_le_log (by norm_num) (by linarith)))
      exact Real.sq_sqrt (Real.rpow_nonneg hl.le p)
    have hsq2 : ∀ i : Fin (m n),
        Real.sqrt ((score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹) ^ 2 =
          (score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹ := fun i =>
      Real.sq_sqrt (hnonneg ⟨n, i⟩)
    simp_rw [hprod_eq, hsq1, hsq2] at hcs
    have hc₀2 : c₀ ^ 2 ≤
        (∑ i : Fin (m n), (Real.log (4 + score c (V n i))) ^ p) *
        (∑ i : Fin (m n), (score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹) :=
      (pow_le_pow_left₀ hc₀.le (hlower n) 2).trans hcs
    have hLpos : 0 < ∑ i : Fin (m n), (Real.log (4 + score c (V n i))) ^ p := by
      by_contra hle0
      push Not at hle0
      have hge0 : 0 ≤ ∑ i : Fin (m n), (Real.log (4 + score c (V n i))) ^ p :=
        Finset.sum_nonneg fun i _ => by
          have hs : 0 < score c (V n i) :=
            lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_score_of_not_attracting hout (V n i))
          have hl : 0 < Real.log (4 + score c (V n i)) :=
            lt_of_lt_of_le (by norm_num) (le_trans log_four_gt_one.le (Real.log_le_log (by norm_num) (by linarith)))
          exact Real.rpow_nonneg hl.le p
      have heq0 : ∑ i : Fin (m n), (Real.log (4 + score c (V n i))) ^ p = 0 := le_antisymm hle0 hge0
      rw [heq0, zero_mul] at hc₀2
      nlinarith [sq_pos_of_pos hc₀]
    rw [inv_le_iff_one_le_mul₀' hLpos]
    have hmul := mul_le_mul_of_nonneg_left hc₀2 (sq_nonneg c₀⁻¹)
    rw [← mul_pow, inv_mul_cancel₀ hc₀.ne', one_pow] at hmul
    linarith [show c₀⁻¹ ^ 2 * ((∑ i : Fin (m n), (Real.log (4 + score c (V n i))) ^ p) *
      (∑ i : Fin (m n), (score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹)) =
      (∑ i : Fin (m n), (Real.log (4 + score c (V n i))) ^ p) *
      (c₀⁻¹ ^ 2 * ∑ i : Fin (m n), (score c (V n i) * (Real.log (4 + score c (V n i))) ^ p)⁻¹) by ring]
  exact Summable.of_nonneg_of_le
    (fun n => inv_nonneg.mpr (Finset.sum_nonneg fun i _ => by
      have hs : 0 < score c (V n i) :=
        lt_of_lt_of_le (by norm_num) (one_div_sixteen_le_score_of_not_attracting hout (V n i))
      have hl : 0 < Real.log (4 + score c (V n i)) :=
        lt_of_lt_of_le (by norm_num) (le_trans log_four_gt_one.le (Real.log_le_log (by norm_num) (by linarith)))
      exact Real.rpow_nonneg hl.le p))
    hbound (hshell.mul_left _)

private lemma volume_eq_zero_iff_inter_globalLogScoreSummable {S : Set ℂ}
    (hinf : S ⊆ {c : ℂ | Renorm.InfiniteReturns c}) :
    volume S = 0 ↔ volume {c : ℂ | c ∈ S ∧ GlobalLogScoreSummable c} = 0 := by
  constructor
  · intro hS
    exact measure_mono_null (fun _ hc => hc.1) hS
  · intro hSG
    have hsub : S ⊆ {c : ℂ | c ∈ S ∧ GlobalLogScoreSummable c} ∪
        {c : ℂ | c ∉ attracting ∧ ¬GlobalLogScoreSummable c} := by
      intro c hc
      by_cases hg : GlobalLogScoreSummable c
      · exact Or.inl ⟨hc, hg⟩
      · exact Or.inr ⟨(hinf hc).exceptional_mem.2, hg⟩
    exact measure_mono_null hsub
      (measure_union_null hSG volume_not_attracting_not_globalLogScoreSummable)

public theorem volume_infiniteReturns_eq_zero_iff_fivefold_global_log_score_cells :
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
        GlobalLogScoreSummable c} = 0 ∧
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
        GlobalLogScoreSummable c} = 0 ∧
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
        GlobalLogScoreSummable c} = 0 ∧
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
        GlobalLogScoreSummable c} = 0 ∧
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
        GlobalLogScoreSummable c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_optimal_sublevel_generic_coverage_cells]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [volume_eq_zero_iff_inter_globalLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]
  · rw [volume_eq_zero_iff_inter_globalLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]
  · rw [volume_eq_zero_iff_inter_globalLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]
  · rw [volume_eq_zero_iff_inter_globalLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]
  · rw [volume_eq_zero_iff_inter_globalLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]

end
end MandelbrotArea.QuadTransferKoebeGlobalLogScoreRelativeDistortionBridge
