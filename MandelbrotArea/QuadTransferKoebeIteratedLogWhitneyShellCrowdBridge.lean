module

public import MandelbrotArea.QuadTransferKoebeGlobalLogScoreRelativeDistortionBridge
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
# Pass 183: Sharp Iterated-Log Global Score Summability, Countable Whitney-Cover Relative-Distortion Zero-Area Theorem & Unconditional Cell 3 Shell-Disjointness Narrowing

1. Theorem 1 (whitney_cover_relative_distortion_zero_area):
   Countable Whitney / ball-cover relative-distortion zero-area theorem on
   MandelbrotArea.Periods.components (zero holomorphicity, zero differentiability, zero
   injectivity, zero shrinking or tree nesting): if K U ⊆ ⋃ j, closedBall (w U j) (ρ U j / jac U)
   with ∑' j, ofReal ((ρ U j)^2) ≤ ofReal (A U), then volume {c | ∃ U injective, (∀ n, c ∈ K (U n))
   ∧ ∑' n, ofReal ((A (U n))⁻¹) = ⊤} = 0.
2. Theorem 2 (ae_global_iterated_log_score_summable,
   volume_not_attracting_not_globalIteratedLogScoreSummable):
   Upgrades Pass 182's GlobalLogScoreSummable to the strictly sharper iterated-log profile
     ∑' U : ↑components, ofReal ((score c U * log (4 + score c U) * (log (log (16 + score c U)))^p)⁻¹) ≠ ⊤
   simultaneously for EVERY p > 1, for almost every c ∉ attracting (proved via dyadic annuli +
   dyadic Cauchy condensation + Tonelli, zero polar coordinates).
3. Theorem 3 (multiScaleShellCrowd_shells_pairwise_disjoint,
   multiScaleShellCrowd_iterated_log_summable, volume_slowLogShellCrowd_eq_zero):
   Unconditionally deduces pairwise disjointness of the geometric-shell component sets S_n
   directly from MultiScaleShellCrowd c (NO extra injectivity hypothesis across shells!),
   proves global iterated-log summability over ⋃ n, S_n, and unconditionally proves volume = 0
   for the slow/polylogarithmic Cell 3 sub-regime SlowLogShellCrowd.
4. Theorem 4 (volume_infiniteReturns_eq_zero_iff_fivefold_iterated_log_score_cells):
   Upgrades Pass 182's exact 5-cell equivalence by intersecting ALL 5 open cells with
   GlobalIteratedLogScoreSummable c.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.QuadTransferKoebeIteratedLogWhitneyShellCrowdBridge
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
open MandelbrotArea.QuadTransferKoebeGlobalLogScoreRelativeDistortionBridge

/-- **Original Theorem 1 (Countable Whitney / Ball-Cover Relative-Distortion Zero-Area Theorem):**
For any measurable container family `K : ↑components → Set ℂ` covered by countable balls
`closedBall (w U j) (ρ U j / jac U)` with squared-radius sum `≤ A U`, the locus of parameters
hit by an injective sequence `U : ℕ → ↑components` with `∑' n, ofReal ((A (U n))⁻¹) = ⊤` has
planar Lebesgue measure zero (zero holomorphicity, shrinking, nesting, or disjointness needed). -/
public theorem whitney_cover_relative_distortion_zero_area
    {K : ↑components → Set ℂ} {w : ↑components → ℕ → ℂ} {ρ : ↑components → ℕ → ℝ}
    {A : ↑components → ℝ}
    (hmeas : ∀ U, MeasurableSet (K U))
    (hρ : ∀ U j, 0 ≤ ρ U j)
    (hA : ∀ U, 0 < A U)
    (hcov : ∀ U, K U ⊆ ⋃ j : ℕ, closedBall (w U j) (ρ U j / jac U))
    (hsum : ∀ U, (∑' j : ℕ, ENNReal.ofReal ((ρ U j) ^ 2)) ≤ ENNReal.ofReal (A U)) :
    volume {c : ℂ | ∃ U : ℕ → ↑components, Function.Injective U ∧
      (∀ n, c ∈ K (U n)) ∧ (∑' n : ℕ, ENNReal.ofReal ((A (U n))⁻¹)) = ⊤} = 0 := by
  refine relative_distortion_zero_area hmeas hA fun U => ?_
  calc volume (K U)
      ≤ volume (⋃ j : ℕ, closedBall (w U j) (ρ U j / jac U)) := measure_mono (hcov U)
    _ ≤ ∑' j : ℕ, volume (closedBall (w U j) (ρ U j / jac U)) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((ρ U j) ^ 2) * volume U.val := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [Complex.volume_closedBall]
        have hfin : volume U.val ≠ ⊤ :=
          measure_ne_top_of_subset (component_sub U) Interior.finite_M
        rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
          ← ENNReal.ofReal_mul (sq_nonneg _),
          show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π from by
            rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
          ← ENNReal.ofReal_pow (div_nonneg (hρ U j) (jac_pos U).le),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hce : π ≤ jac U ^ 2 * volume.real U.val := (center_estimate U).2
        have hjac2 : 0 < jac U ^ 2 := sq_pos_of_pos (jac_pos U)
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hjac2]
        have h1 := mul_le_mul_of_nonneg_left hce (sq_nonneg (ρ U j))
        linarith
    _ = (∑' j : ℕ, ENNReal.ofReal ((ρ U j) ^ 2)) * volume U.val := ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal (A U) * volume U.val := mul_le_mul_left (hsum U) _

/-- Sharp iterated-log global score summability over ALL hyperbolic components `U : ↑components`
simultaneously, for EVERY exponent `p > 1`. Strictly stronger than `GlobalLogScoreSummable c`. -/
@[expose] public def GlobalIteratedLogScoreSummable (c : ℂ) : Prop :=
  ∀ p : ℝ, 1 < p →
    (∑' U : ↑components,
      ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
        (Real.log (Real.log (16 + score c U))) ^ p)⁻¹)) ≠ ⊤

private lemma volume_attracting_lt_top : volume attracting < ⊤ :=
  lt_of_le_of_lt (measure_mono all_subset) Interior.finite_M.lt_top

private lemma score_ge_one_div_sixteen {c : ℂ} (hout : c ∉ attracting) (U : ↑components) :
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

private lemma log_log_sixteen_gt_one : (1 : ℝ) < Real.log (Real.log 16) := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog16 : Real.exp 1 < Real.log 16 := by
    have h1 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (Real.log 16) := Real.log_lt_log (Real.exp_pos 1) hlog16

private lemma log_lower_dyadic (m : ℕ) {s : ℝ} (hs : (2 : ℝ) ^ m / 16 ≤ s) :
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

private lemma log_log_lower_dyadic (k m : ℕ) (hkm : 2 ^ k ≤ m + 1) {s : ℝ}
    (hs : (2 : ℝ) ^ m / 16 ≤ s) :
    (Real.log 2 / 4) * ((k : ℝ) + 1) ≤ Real.log (Real.log (16 + s)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    linarith
  by_cases hk : k ≤ 3
  · have hk1 : (k : ℝ) + 1 ≤ 4 := by exact_mod_cast (show k + 1 ≤ 4 by omega)
    have h16 : (16 : ℝ) ≤ 16 + s := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ m / 16 := by positivity
      linarith
    have hll : (1 : ℝ) < Real.log (Real.log (16 + s)) :=
      lt_of_lt_of_le log_log_sixteen_gt_one
        (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) h16))
    calc (Real.log 2 / 4) * ((k : ℝ) + 1)
        ≤ (Real.log 2 / 4) * 4 := by nlinarith
      _ = Real.log 2 := by ring
      _ ≤ 1 := hlog2_lt1.le
      _ ≤ Real.log (Real.log (16 + s)) := hll.le
  · push Not at hk
    have hk4 : 4 ≤ k := by omega
    have hm15 : 15 ≤ m := by
      have : 16 ≤ 2 ^ k := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk4
      omega
    have hlog16s : (2 : ℝ) ^ (k - 2) ≤ Real.log (16 + s) := by
      have hpow : (2 : ℝ) ^ (m - 4) ≤ 16 + s := by
        have h1 : (2 : ℝ) ^ m / 16 = (2 : ℝ) ^ (m - 4) := by
          have hsplit : m = (m - 4) + 4 := by omega
          conv_lhs => rw [hsplit, pow_add]
          norm_num
        linarith
      have hlog_pow : ((m - 4 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (16 + s) := by
        calc ((m - 4 : ℕ) : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ (m - 4)) := (Real.log_pow 2 (m - 4)).symm
          _ ≤ Real.log (16 + s) := Real.log_le_log (by positivity) hpow
      have h2k : (2 : ℝ) ^ (k - 2) ≤ ((m - 4 : ℕ) : ℝ) * Real.log 2 := by
        have hnat : 2 * 2 ^ (k - 2) ≤ m - 4 := by
          have h2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
            have hs : k = (k - 2) + 2 := by omega
            conv_lhs => rw [hs, pow_add]
            ring
          have h16 : 4 ≤ 2 ^ (k - 2) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hreal : 2 * (2 : ℝ) ^ (k - 2) ≤ ((m - 4 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hlog2_gt : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have h := Real.log_two_gt_d9
          linarith
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k - 2) by positivity]
      exact h2k.trans hlog_pow
    have hll_pow : ((k - 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.log (16 + s)) := by
      calc ((k - 2 : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (k - 2)) := (Real.log_pow 2 (k - 2)).symm
        _ ≤ Real.log (Real.log (16 + s)) := Real.log_le_log (by positivity) hlog16s
    have hlin : (k : ℝ) + 1 ≤ 4 * ((k - 2 : ℕ) : ℝ) := by
      have hnat : k + 1 ≤ 4 * (k - 2) := by omega
      exact_mod_cast hnat
    have hdiv : ((k : ℝ) + 1) / 4 ≤ ((k - 2 : ℕ) : ℝ) := by linarith
    calc (Real.log 2 / 4) * ((k : ℝ) + 1)
        = (((k : ℝ) + 1) / 4) * Real.log 2 := by ring
      _ ≤ ((k - 2 : ℕ) : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hdiv hlog2_pos.le
      _ ≤ Real.log (Real.log (16 + s)) := hll_pow

private lemma score_meas (U : ↑components) : Measurable (fun c : ℂ => score c U) := by
  unfold score
  exact (((continuous_id.dist continuous_const).mul continuous_const).pow 2).measurable

private lemma iterated_log_lintegral_bound {p : ℝ} (hp : 1 < p) (U : ↑components) :
    ∫⁻ c in attractingᶜ,
      ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
        (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume ≤
      ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p *
        ∑' k : ℕ, ((k : ℝ) + 1) ^ (-p)) * volume U.val := by
  let A : ℕ → Set ℂ := fun m =>
    {c : ℂ | (2 : ℝ) ^ m / 16 ≤ score c U ∧ score c U < (2 : ℝ) ^ (m + 1) / 16}
  let B : ℕ → Set ℂ := fun k => ⋃ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), A m
  have hcover : attractingᶜ ⊆ ⋃ k : ℕ, B k := by
    intro c hc
    have hge : (1 : ℝ) / 16 ≤ score c U := score_ge_one_div_sixteen hc U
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
      · rw [hm0, pow_zero]; linarith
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
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmemIco, by constructor <;> linarith⟩⟩⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_real : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have h2 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
      h1.comp_injective Nat.succ_injective
    refine h2.congr fun k => ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
  have hblock : ∀ k : ℕ,
      ∫⁻ c in B k, ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
        (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume ≤
        ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) * volume U.val := by
    intro k
    have hpiece : ∀ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
        ∫⁻ c in A m, ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
          (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume ≤
          ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p *
            ((k : ℝ) + 1) ^ (-p) / (2 : ℝ) ^ k) * volume U.val := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hkm : 2 ^ k ≤ m + 1 := by omega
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
          show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π from by
            rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal],
          ← ENNReal.ofReal_pow (div_nonneg (Real.sqrt_nonneg _) (jac_pos U).le),
          ← ENNReal.ofReal_mul (by positivity)]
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
          ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
            (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ≤
            ENNReal.ofReal ((16 / (2 : ℝ) ^ m) * (6 / (Real.log 2 * (2 : ℝ) ^ k)) *
              (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) := by
        intro c hc
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog1 : (Real.log 2 / 6) * (2 : ℝ) ^ k ≤ Real.log (4 + score c U) := by
          have h1 := log_lower_dyadic m hc.1
          have h2 : (2 : ℝ) ^ k ≤ (m : ℝ) + 1 := by exact_mod_cast hkm
          nlinarith
        have hlog2 : (Real.log 2 / 4) * ((k : ℝ) + 1) ≤ Real.log (Real.log (16 + score c U)) :=
          log_log_lower_dyadic k m hkm hc.1
        have hpow_lb : ((Real.log 2 / 4) * ((k : ℝ) + 1)) ^ p ≤
            (Real.log (Real.log (16 + score c U))) ^ p :=
          Real.rpow_le_rpow (by positivity) hlog2 (by linarith)
        have hprod1 : ((2 : ℝ) ^ m / 16) * ((Real.log 2 / 6) * (2 : ℝ) ^ k) ≤
            score c U * Real.log (4 + score c U) :=
          mul_le_mul hc.1 hlog1 (by positivity) (le_trans (by positivity) hc.1)
        have hprod2 : (((2 : ℝ) ^ m / 16) * ((Real.log 2 / 6) * (2 : ℝ) ^ k)) *
            (((Real.log 2 / 4) * ((k : ℝ) + 1)) ^ p) ≤
            score c U * Real.log (4 + score c U) * (Real.log (Real.log (16 + score c U))) ^ p :=
          mul_le_mul hprod1 hpow_lb (by positivity) (le_trans (by positivity) hprod1)
        have hinv := inv_anti₀ (by positivity) hprod2
        refine hinv.trans_eq ?_
        rw [mul_inv, mul_inv, inv_div, Real.mul_rpow (by positivity) (by positivity), mul_inv,
          mul_inv, inv_div, ← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_neg (by positivity)]
        field_simp
      calc ∫⁻ c in A m, ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
            (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume
          ≤ ∫⁻ _ in A m, ENNReal.ofReal ((16 / (2 : ℝ) ^ m) * (6 / (Real.log 2 * (2 : ℝ) ^ k)) *
              (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) ∂volume :=
            setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
        _ = ENNReal.ofReal ((16 / (2 : ℝ) ^ m) * (6 / (Real.log 2 * (2 : ℝ) ^ k)) *
              (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) * volume (A m) :=
            setLIntegral_const (A m) _
        _ ≤ ENNReal.ofReal ((16 / (2 : ℝ) ^ m) * (6 / (Real.log 2 * (2 : ℝ) ^ k)) *
              (4 / Real.log 2) ^ p * ((k : ℝ) + 1) ^ (-p)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (m + 1) / 16) * volume U.val) :=
            mul_le_mul_right hvol _
        _ = ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p *
              ((k : ℝ) + 1) ^ (-p) / (2 : ℝ) ^ k) * volume U.val := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [pow_succ]
            field_simp
            ring
    have hcard : (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
      rw [Nat.card_Ico]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      omega
    calc ∫⁻ c in B k, ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
          (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume
        ≤ ∑ m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
            ∫⁻ c in A m, ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
              (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume := by
          have hBeq : B k = ⋃ m : ↑(Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)), A m.1 := by
            ext c; simp [B]
          rw [hBeq]
          refine (lintegral_iUnion_le _ _).trans_eq ?_
          rw [tsum_fintype]
          exact Finset.sum_coe_sort (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)) (fun m => ∫⁻ c in A m, ENNReal.ofReal ((score c U * Real.log (4 + score c U) * (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume)
      _ ≤ ∑ _m ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
            ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p *
              ((k : ℝ) + 1) ^ (-p) / (2 : ℝ) ^ k) * volume U.val :=
          Finset.sum_le_sum hpiece
      _ = ((2 ^ k : ℕ) : ℝ≥0∞) *
            (ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p *
              ((k : ℝ) + 1) ^ (-p) / (2 : ℝ) ^ k) * volume U.val) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p *
            ((k : ℝ) + 1) ^ (-p)) * volume U.val := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          push_cast
          field_simp
  calc ∫⁻ c in attractingᶜ,
        ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
          (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume
      ≤ ∫⁻ c in ⋃ k : ℕ, B k,
          ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
            (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume :=
        lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ c in B k,
          ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
            (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) ∂volume :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p *
          ((k : ℝ) + 1) ^ (-p)) * volume U.val :=
        ENNReal.tsum_le_tsum hblock
    _ = (∑' k : ℕ, ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p *
          ((k : ℝ) + 1) ^ (-p))) * volume U.val :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ p *
          ∑' k : ℕ, ((k : ℝ) + 1) ^ (-p)) * volume U.val := by
        congr 1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum_real.mul_left _),
          tsum_mul_left]

/-- **Original Theorem 2A (Sharp Unconditional Iterated-Log Global Score Summability):**
For almost every `c ∉ attracting`, `GlobalIteratedLogScoreSummable c` holds simultaneously for
EVERY exponent `p > 1`. -/
public theorem ae_global_iterated_log_score_summable :
    ∀ᵐ c ∂volume, c ∉ attracting → GlobalIteratedLogScoreSummable c := by
  have hfixed : ∀ n : ℕ,
      ∀ᵐ c ∂volume, c ∉ attracting →
        (∑' U : ↑components,
          ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
            (Real.log (Real.log (16 + score c U))) ^ (1 + ((n : ℝ) + 1)⁻¹))⁻¹)) ≠ ⊤ := by
    intro n
    have hp : (1 : ℝ) < 1 + ((n : ℝ) + 1)⁻¹ := by
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hmeas_attr : MeasurableSet attractingᶜ := by
      rw [← components_cover]
      exact (MeasurableSet.iUnion fun U => (component_open U.property).measurableSet).compl
    have hmeasU : ∀ U : ↑components,
        Measurable (fun c : ℂ =>
          ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
            (Real.log (Real.log (16 + score c U))) ^ (1 + ((n : ℝ) + 1)⁻¹))⁻¹)) := fun U =>
      ENNReal.measurable_ofReal.comp
        ((((score_meas U).mul
          (Real.measurable_log.comp (measurable_const.add (score_meas U)))).mul
          ((Real.measurable_log.comp (Real.measurable_log.comp
            (measurable_const.add (score_meas U)))).pow_const _)).inv)
    have hint : ∫⁻ c in attractingᶜ,
        (∑' U : ↑components,
          ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
            (Real.log (Real.log (16 + score c U))) ^ (1 + ((n : ℝ) + 1)⁻¹))⁻¹)) ∂volume < ⊤ := by
      rw [lintegral_tsum (fun U => (hmeasU U).aemeasurable)]
      calc ∑' U : ↑components, ∫⁻ c in attractingᶜ,
            ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
              (Real.log (Real.log (16 + score c U))) ^ (1 + ((n : ℝ) + 1)⁻¹))⁻¹) ∂volume
          ≤ ∑' U : ↑components,
              ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ (1 + ((n : ℝ) + 1)⁻¹) *
                ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + ((n : ℝ) + 1)⁻¹))) * volume U.val :=
            ENNReal.tsum_le_tsum fun U => iterated_log_lintegral_bound hp U
        _ = ENNReal.ofReal ((12 / Real.log 2) * (4 / Real.log 2) ^ (1 + ((n : ℝ) + 1)⁻¹) *
              ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + ((n : ℝ) + 1)⁻¹))) * volume attracting := by
            rw [ENNReal.tsum_mul_left, component_sum]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_attracting_lt_top
    have hae_res := ae_lt_top (Measurable.tsum hmeasU) hint.ne
    rw [ae_restrict_iff' hmeas_attr] at hae_res
    exact hae_res.mono fun c hc hout => (hc hout).ne
  filter_upwards [ae_all_iff.mpr hfixed] with c hc hout p hp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
  have hpn : 1 + ((n : ℝ) + 1)⁻¹ ≤ p := by
    rw [one_div] at hn
    linarith
  have hle : (∑' U : ↑components,
      ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
        (Real.log (Real.log (16 + score c U))) ^ p)⁻¹)) ≤
      ∑' U : ↑components,
        ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
          (Real.log (Real.log (16 + score c U))) ^ (1 + ((n : ℝ) + 1)⁻¹))⁻¹) := by
    refine ENNReal.tsum_le_tsum fun U => ENNReal.ofReal_le_ofReal ?_
    have hs_pos : 0 < score c U :=
      lt_of_lt_of_le (by norm_num) (score_ge_one_div_sixteen hout U)
    have hlog1_pos : 0 < Real.log (4 + score c U) :=
      Real.log_pos (by linarith)
    have hll_ge : (1 : ℝ) ≤ Real.log (Real.log (16 + score c U)) :=
      le_trans log_log_sixteen_gt_one.le
        (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith)))
    have hpow : (Real.log (Real.log (16 + score c U))) ^ (1 + ((n : ℝ) + 1)⁻¹) ≤
        (Real.log (Real.log (16 + score c U))) ^ p :=
      Real.rpow_le_rpow_of_exponent_le hll_ge hpn
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (mul_nonneg hs_pos.le hlog1_pos.le))
  exact ne_top_of_le_ne_top (hc n hout) hle

/-- **Original Theorem 2B (Zero-Area Form):** -/
public theorem volume_not_attracting_not_globalIteratedLogScoreSummable :
    volume {c : ℂ | c ∉ attracting ∧ ¬GlobalIteratedLogScoreSummable c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_global_iterated_log_score_summable] with c hc h
  exact h.2 (hc h.1)

/-- **Original Theorem 3A (Unconditional Shell-Disjointness on Cell 3 `MultiScaleShellCrowd`):**
In any `MultiScaleShellCrowd` witness `(r₀, m, V)` with `r n = r₀ * 16⁻ⁿ`, components from
distinct shells `n₁ ≠ n₂` are AUTOMATICALLY distinct (`V n₁ i.castSucc ≠ V n₂ j.castSucc`),
with ZERO extra injectivity assumptions. -/
public theorem multiScaleShellCrowd_shells_pairwise_disjoint {c : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {m : ℕ → ℕ} {V : ∀ n : ℕ, Fin (m n + 1) → ↑components}
    (hball : ∀ n (i : Fin (m n)),
      ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
        attracting ∩ {z : ℂ | (r₀ * ((16 : ℝ)⁻¹) ^ n) / 4 < dist c z ∧
          dist c z < 3 * (r₀ * ((16 : ℝ)⁻¹) ^ n)}) :
    ∀ {n₁ n₂ : ℕ}, n₁ ≠ n₂ → ∀ (i : Fin (m n₁)) (j : Fin (m n₂)),
      V n₁ i.castSucc ≠ V n₂ j.castSucc := by
  have hmem : ∀ n (i : Fin (m n)),
      (r₀ * ((16 : ℝ)⁻¹) ^ n) / 4 < dist c (central (V n i.castSucc)).val ∧
      dist c (central (V n i.castSucc)).val < 3 * (r₀ * ((16 : ℝ)⁻¹) ^ n) := fun n i =>
    (hball n i (mem_ball_self (div_pos one_pos (by linarith [jac_pos (V n i.castSucc)])))).2
  intro n₁ n₂ hne i j heq
  wlog hlt : n₁ < n₂ generalizing n₁ n₂ i j
  · exact this hne.symm j i heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have h1 := (hmem n₁ i).1
  have h2 := (hmem n₂ j).2
  rw [heq] at h1
  have hpow : ((16 : ℝ)⁻¹) ^ n₂ ≤ ((16 : ℝ)⁻¹) ^ (n₁ + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
  have hr2 : r₀ * ((16 : ℝ)⁻¹) ^ n₂ ≤ r₀ * ((16 : ℝ)⁻¹) ^ n₁ / 16 := by
    calc r₀ * ((16 : ℝ)⁻¹) ^ n₂
        ≤ r₀ * ((16 : ℝ)⁻¹) ^ (n₁ + 1) := mul_le_mul_of_nonneg_left hpow hr₀.le
      _ = r₀ * ((16 : ℝ)⁻¹) ^ n₁ / 16 := by rw [pow_succ]; ring
  have hr1_pos : 0 < r₀ * ((16 : ℝ)⁻¹) ^ n₁ := by positivity
  linarith

/-- Slow/polylogarithmic shell-crowding sub-regime of Cell 3 (`MultiScaleShellCrowd` with
shell-wise distinct components whose iterated-log Cauchy–Schwarz reciprocal series diverges). -/
@[expose] public def SlowLogShellCrowd (c : ℂ) : Prop :=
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
        (∑ i : Fin (m n), Real.log (4 + score c (V n i.castSucc)) *
          (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹)

/-- **Original Theorem 3B (Unconditional Zero-Area Elimination of `SlowLogShellCrowd` in Cell 3):**
Combines `ae_global_iterated_log_score_summable`, `multiScaleShellCrowd_shells_pairwise_disjoint`,
and Cauchy–Schwarz to prove `volume {c : ℂ | c ∉ attracting ∧ SlowLogShellCrowd c} = 0`. -/
public theorem volume_slowLogShellCrowd_eq_zero :
    volume {c : ℂ | c ∉ attracting ∧ SlowLogShellCrowd c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_global_iterated_log_score_summable] with c hc h
  obtain ⟨hout, C₀, r₀, hC₀, hr₀, m, V, _hm, hshell_inj, hball, hlower, p, hp, hnotSum⟩ := h
  have hglob : GlobalIteratedLogScoreSummable c := hc hout
  have hinj : Function.Injective (fun x : Σ n : ℕ, Fin (m n) => V x.1 x.2.castSucc) := by
    intro x y hxy
    by_cases hn : x.1 = y.1
    · cases x; cases y; simp only at hn; subst hn
      exact Sigma.ext rfl (heq_of_eq (hshell_inj _ hxy))
    · exact False.elim (multiScaleShellCrowd_shells_pairwise_disjoint hr₀ hball hn x.2 y.2 hxy)
  have hnonneg : ∀ x : Σ n : ℕ, Fin (m n),
      0 ≤ (score c (V x.1 x.2.castSucc) * Real.log (4 + score c (V x.1 x.2.castSucc)) *
        (Real.log (Real.log (16 + score c (V x.1 x.2.castSucc)))) ^ p)⁻¹ := fun x => by
    have hs : 0 < score c (V x.1 x.2.castSucc) :=
      lt_of_lt_of_le (by norm_num) (score_ge_one_div_sixteen hout (V x.1 x.2.castSucc))
    have hl1 : 0 < Real.log (4 + score c (V x.1 x.2.castSucc)) := Real.log_pos (by linarith)
    have hl2 : 0 < Real.log (Real.log (16 + score c (V x.1 x.2.castSucc))) :=
      lt_of_lt_of_le (by norm_num) (le_trans log_log_sixteen_gt_one.le
        (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))))
    positivity
  have hshell_ne : (∑' n : ℕ, ENNReal.ofReal
      (∑ i : Fin (m n), (score c (V n i.castSucc) * Real.log (4 + score c (V n i.castSucc)) *
        (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹)) ≠ ⊤ := by
    have hle : (∑' x : Σ n : ℕ, Fin (m n),
        ENNReal.ofReal ((score c (V x.1 x.2.castSucc) * Real.log (4 + score c (V x.1 x.2.castSucc)) *
          (Real.log (Real.log (16 + score c (V x.1 x.2.castSucc)))) ^ p)⁻¹)) ≤
        ∑' U : ↑components, ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
          (Real.log (Real.log (16 + score c U))) ^ p)⁻¹) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun U => ENNReal.ofReal ((score c U * Real.log (4 + score c U) *
          (Real.log (Real.log (16 + score c U))) ^ p)⁻¹))
    have hne := ne_top_of_le_ne_top (hglob p hp) hle
    have heq : (∑' n : ℕ, ENNReal.ofReal
        (∑ i : Fin (m n), (score c (V n i.castSucc) * Real.log (4 + score c (V n i.castSucc)) *
          (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹)) =
        ∑' x : Σ n : ℕ, Fin (m n),
          ENNReal.ofReal ((score c (V x.1 x.2.castSucc) * Real.log (4 + score c (V x.1 x.2.castSucc)) *
            (Real.log (Real.log (16 + score c (V x.1 x.2.castSucc)))) ^ p)⁻¹) := by
      rw [ENNReal.tsum_sigma (f := fun n (i : Fin (m n)) =>
        ENNReal.ofReal ((score c (V n i.castSucc) * Real.log (4 + score c (V n i.castSucc)) *
          (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹))]
      refine tsum_congr fun n => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg ⟨n, i⟩), tsum_fintype]
    rw [heq]
    exact hne
  have hshell : Summable (fun n : ℕ =>
      ∑ i : Fin (m n), (score c (V n i.castSucc) * Real.log (4 + score c (V n i.castSucc)) *
        (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹) :=
    (ENNReal.summable_toReal hshell_ne).congr fun n =>
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hnonneg ⟨n, i⟩)
  apply hnotSum
  have hc₀_pos : 0 < 1 / (4 * C₀) := by positivity
  have hbound : ∀ n : ℕ,
      (∑ i : Fin (m n), Real.log (4 + score c (V n i.castSucc)) *
        (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹ ≤
        (4 * C₀) ^ 2 * (∑ i : Fin (m n), (score c (V n i.castSucc) *
          Real.log (4 + score c (V n i.castSucc)) *
          (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹) := by
    intro n
    let L : Fin (m n) → ℝ := fun i =>
      Real.log (4 + score c (V n i.castSucc)) *
        (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p
    have hL_pos : ∀ i : Fin (m n), 0 < L i := fun i => by
      have hs : 0 < score c (V n i.castSucc) :=
        lt_of_lt_of_le (by norm_num) (score_ge_one_div_sixteen hout (V n i.castSucc))
      have hl1 : 0 < Real.log (4 + score c (V n i.castSucc)) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log (Real.log (16 + score c (V n i.castSucc))) :=
        lt_of_lt_of_le (by norm_num) (le_trans log_log_sixteen_gt_one.le
          (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))))
      exact mul_pos hl1 (Real.rpow_pos_of_pos hl2 p)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m n)))
      (fun i => Real.sqrt (L i))
      (fun i => Real.sqrt ((score c (V n i.castSucc) * L i)⁻¹))
    have hprod_eq : ∀ i : Fin (m n),
        Real.sqrt (L i) * Real.sqrt ((score c (V n i.castSucc) * L i)⁻¹) =
        (Real.sqrt (score c (V n i.castSucc)))⁻¹ := fun i => by
      rw [← Real.sqrt_mul (hL_pos i).le, mul_inv, mul_left_comm,
        mul_inv_cancel₀ (hL_pos i).ne', mul_one, Real.sqrt_inv]
    have hsq1 : ∀ i : Fin (m n), Real.sqrt (L i) ^ 2 = L i := fun i => Real.sq_sqrt (hL_pos i).le
    have hsq2 : ∀ i : Fin (m n),
        Real.sqrt ((score c (V n i.castSucc) * L i)⁻¹) ^ 2 =
        (score c (V n i.castSucc) * L i)⁻¹ := fun i => by
      have hs : 0 < score c (V n i.castSucc) :=
        lt_of_lt_of_le (by norm_num) (score_ge_one_div_sixteen hout (V n i.castSucc))
      exact Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg hs.le (hL_pos i).le))
    simp_rw [hprod_eq, hsq1, hsq2] at hcs
    have hc2 : (1 / (4 * C₀)) ^ 2 ≤ (∑ i : Fin (m n), L i) *
        (∑ i : Fin (m n), (score c (V n i.castSucc) * L i)⁻¹) :=
      (pow_le_pow_left₀ hc₀_pos.le (hlower n) 2).trans hcs
    have hsumL_pos : 0 < ∑ i : Fin (m n), L i := by
      by_contra hle0
      push Not at hle0
      have hge0 : 0 ≤ ∑ i : Fin (m n), L i := Finset.sum_nonneg fun i _ => (hL_pos i).le
      have heq0 : ∑ i : Fin (m n), L i = 0 := le_antisymm hle0 hge0
      rw [heq0, zero_mul] at hc2
      nlinarith [sq_pos_of_pos hc₀_pos]
    change (∑ i : Fin (m n), L i)⁻¹ ≤
      (4 * C₀) ^ 2 * ∑ i : Fin (m n), (score c (V n i.castSucc) *
        Real.log (4 + score c (V n i.castSucc)) *
        (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹
    have hassoc : (∑ i : Fin (m n), (score c (V n i.castSucc) *
        Real.log (4 + score c (V n i.castSucc)) *
        (Real.log (Real.log (16 + score c (V n i.castSucc)))) ^ p)⁻¹) =
        ∑ i : Fin (m n), (score c (V n i.castSucc) * L i)⁻¹ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [L, mul_assoc]
    rw [hassoc, inv_le_iff_one_le_mul₀' hsumL_pos]
    have hmul := mul_le_mul_of_nonneg_left hc2 (sq_nonneg (4 * C₀))
    have h1 : (4 * C₀) ^ 2 * (1 / (4 * C₀)) ^ 2 = 1 := by field_simp
    linarith
  exact Summable.of_nonneg_of_le
    (fun n => inv_nonneg.mpr (Finset.sum_nonneg fun i _ => by
      have hs : 0 < score c (V n i.castSucc) :=
        lt_of_lt_of_le (by norm_num) (score_ge_one_div_sixteen hout (V n i.castSucc))
      have hl1 : 0 < Real.log (4 + score c (V n i.castSucc)) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log (Real.log (16 + score c (V n i.castSucc))) :=
        lt_of_lt_of_le (by norm_num) (le_trans log_log_sixteen_gt_one.le
          (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))))
      exact mul_nonneg hl1.le (Real.rpow_nonneg hl2.le p)))
    hbound (hshell.mul_left _)

private lemma volume_eq_zero_iff_inter_globalIteratedLogScoreSummable {S : Set ℂ}
    (hinf : S ⊆ {c : ℂ | Renorm.InfiniteReturns c}) :
    volume S = 0 ↔ volume {c : ℂ | c ∈ S ∧ GlobalIteratedLogScoreSummable c} = 0 := by
  constructor
  · intro hS
    exact measure_mono_null (fun _ hc => hc.1) hS
  · intro hSG
    have hsub : S ⊆ {c : ℂ | c ∈ S ∧ GlobalIteratedLogScoreSummable c} ∪
        {c : ℂ | c ∉ attracting ∧ ¬GlobalIteratedLogScoreSummable c} := by
      intro c hc
      by_cases hg : GlobalIteratedLogScoreSummable c
      · exact Or.inl ⟨hc, hg⟩
      · exact Or.inr ⟨(hinf hc).exceptional_mem.2, hg⟩
    exact measure_mono_null hsub
      (measure_union_null hSG volume_not_attracting_not_globalIteratedLogScoreSummable)

public theorem volume_infiniteReturns_eq_zero_iff_fivefold_iterated_log_score_cells :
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
        GlobalIteratedLogScoreSummable c} = 0 ∧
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
        GlobalIteratedLogScoreSummable c} = 0 ∧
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
        GlobalIteratedLogScoreSummable c} = 0 ∧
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
        GlobalIteratedLogScoreSummable c} = 0 ∧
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
        GlobalIteratedLogScoreSummable c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_global_log_score_cells]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [volume_eq_zero_iff_inter_globalIteratedLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]
  · rw [volume_eq_zero_iff_inter_globalIteratedLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]
  · rw [volume_eq_zero_iff_inter_globalIteratedLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]
  · rw [volume_eq_zero_iff_inter_globalIteratedLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]
  · rw [volume_eq_zero_iff_inter_globalIteratedLogScoreSummable (fun _ h => h.1)]
    refine Eq.to_iff (congrArg (fun S => volume S = 0) ?_); ext c; simp only [Set.mem_ofPred_eq, and_assoc]

end
end MandelbrotArea.QuadTransferKoebeIteratedLogWhitneyShellCrowdBridge
