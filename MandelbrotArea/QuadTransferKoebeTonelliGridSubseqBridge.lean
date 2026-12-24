module

public import MandelbrotArea.QuadTransferKoebeLogFreeShellBudgetBridge
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pass 187: Measurable Dyadic-Grid Tonelli Summability, `c`-Dependent Subsequence-Sparse &
Subset-Filtered Shell/Disk-Window Budget Elimination (Cells 1, 2, 3) & Hidden-Component Bridge (Cell 4)

1. Section 1 (Cells 1 & 2 — Log-Free Disk-Window Budget Tonelli Dyadic-Grid Master Theorem):
   Defines the single-scale disk-window crowding predicate `HasDiskWindowBudgetAt B C₀ r₀ C₁ c n`
   (no lower-annulus `r_n / 4 < dist c z` constraint, matching Cell 1 `StrictInteriorMacroscopicWindowPeer`
   and Cell 2 bounded-ratio `MicroscopicWindowPeer`, using the L¹ window-scale ratio sum
   `∑ (r_n * jac (V i))⁻¹ ≥ 1 / (4 * C₀)`).
   Upgrades Pass 186's 16-adic grid covering to measurable finite grid-unions `U_n` + `lintegral_tsum`
   (Tonelli's theorem), proving `ae_logFreeDiskWindowBudget_summable`:
   for every profile `B : ℕ → ℕ` (`∀ n, 1 ≤ B n`) and almost every `c : ℂ`, for all `C₀ ≥ 1, r₀ > 0, C₁ ≥ 1`,
     `∑' n : ℕ, (if HasDiskWindowBudgetAt B C₀ r₀ C₁ c n then ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹) else 0) ≠ ⊤`.
   Corollary `volume_logFreeSubseqDiskWindowCrowd_eq_zero` eliminates multi-scale disk-window crowding
   along arbitrary `c`-dependent scale sets `S : Set ℕ` with diverging `∑_{n ∈ S} (shellBudgetEnvelope B n)⁻¹`.

2. Section 2 (Cell 3 — `c`-Dependent Subsequence-Sparse & Subset-Filtered Shell-Budget Elimination):
   Defines `HasShellBudgetAt B C₀ r₀ C₁ c n`, proves `ae_logFreeShellBudget_summable` as a direct
   corollary of Section 1, and derives:
   - `volume_logFreeSubseqShellBudgetCrowd_eq_zero` (strictly generalizes Pass 186 from `∀ n` to arbitrary
     `c`-dependent scale sets `S : Set ℕ`, allowing arbitrary super-exponential count spikes off `S`);
   - `volume_subsetLogFreeSubseqShellBudgetCrowd_eq_zero` (even when total shell counts `m n` blow up
     arbitrarily fast, no subset of size `≤ C₁ * B n` can carry a fixed radial-width fraction `1/(4*C₀)`
     along any `c`-dependent scale set `S` with diverging `∑_{n ∈ S} (shellBudgetEnvelope B n)⁻¹`);
   - `volume_liminfBoundedShellCrowd_eq_zero` (`B = fun _ => 1`, eliminating `∃ᶠ n, m n ≤ C₁` along any
     `c`-dependent subsequence without `ZeroAttractingDensity` or score bounds);
   - `volume_subseqLinearShellCrowd_eq_zero` (`B = fun n => n + 1`, eliminating linear shell counts or
     linear-sized heavy subsets along any `c`-dependent harmonic-divergent set of scales).

3. Section 3 (Cell 4 — `Periods.hidden ∩ HasFixedScalePeer ⊆ MicroscopicWindowPeer` &
   Updated 5-Fold Open-Cell Reduction):
   - `hidden_hasFixedScalePeer_imp_microscopicWindowPeer`: unconditionally proves Cell 4 is contained
     in `MicroscopicWindowPeer` on `Periods.hidden`.
   - `volume_infiniteReturns_eq_zero_iff_fivefold_tonelli_grid_cells`: strengthens the unconditional
     5-fold open-cell reduction of `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` by intersecting
     Cell 3 with global a.e. Tonelli dyadic-grid shell-budget summability (bounded & linear profiles)
     and Cell 4 with `MicroscopicWindowPeer c`.
-/

namespace MandelbrotArea.QuadTransferKoebeTonelliGridSubseqBridge

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal Classical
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
open MandelbrotArea.QuadTransferKoebeIteratedLogWhitneyShellCrowdBridge
open MandelbrotArea.QuadTransferKoebeWindowDeficitHolderCollarBridge
open MandelbrotArea.QuadTransferKoebeExteriorRatioPureCountCellBridge
open MandelbrotArea.QuadTransferKoebeLogFreeShellBudgetBridge

/-! ### Helper lemmas for global `(jac U)⁻²` summability and measurable dyadic grid squares -/

private lemma volume_attracting_lt_top'''' : volume attracting < ⊤ :=
  lt_of_le_of_lt (measure_mono all_subset) Interior.finite_M.lt_top

private lemma summable_inv_jac_sq' : Summable (fun U : ↑components => ((jac U) ^ 2)⁻¹) := by
  refine summable_of_sum_le (fun U => by positivity) (c := volume.real attracting / Real.pi) ?_
  intro F
  have hterm : ∀ U : ↑components, ((jac U) ^ 2)⁻¹ ≤ volume.real U.val / Real.pi := fun U => by
    have hjac := jac_pos U
    have hce := (center_estimate U).2
    rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hjac) Real.pi_pos, one_mul]
    linarith
  have hsum_le : ∑ U ∈ F, ((jac U) ^ 2)⁻¹ ≤ (∑ U ∈ F, volume.real U.val) / Real.pi := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun U _ => hterm U
  have hvol_le : ∑ U ∈ F, volume.real U.val ≤ volume.real attracting := by
    have hle_enn : ∑ U ∈ F, volume U.val ≤ volume attracting := by
      calc ∑ U ∈ F, volume U.val
          ≤ ∑' U : ↑components, volume U.val := ENNReal.sum_le_tsum F
        _ = volume attracting := component_sum
    have hfin : volume attracting ≠ ⊤ := volume_attracting_lt_top''''.ne
    have hfin_each : ∀ U ∈ F, volume U.val ≠ ⊤ := fun U _ =>
      measure_ne_top_of_subset (component_sub U) Interior.finite_M
    have htoReal := ENNReal.toReal_mono hfin hle_enn
    rwa [ENNReal.toReal_sum hfin_each] at htoReal
  exact hsum_le.trans (div_le_div_of_nonneg_right hvol_le Real.pi_pos.le)

/-- Dyadic grid square of side `s` indexed by `p : ℤ × ℤ`. -/
private def dGridSq (s : ℝ) (p : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (p.1 : ℝ) * s ≤ z.re ∧ z.re < ((p.1 : ℝ) + 1) * s ∧
           (p.2 : ℝ) * s ≤ z.im ∧ z.im < ((p.2 : ℝ) + 1) * s}

private lemma measurableSet_dGridSq (s : ℝ) (p : ℤ × ℤ) : MeasurableSet (dGridSq s p) := by
  have h1 : MeasurableSet {z : ℂ | (p.1 : ℝ) * s ≤ z.re} :=
    measurableSet_le measurable_const Complex.measurable_re
  have h2 : MeasurableSet {z : ℂ | z.re < ((p.1 : ℝ) + 1) * s} :=
    measurableSet_lt Complex.measurable_re measurable_const
  have h3 : MeasurableSet {z : ℂ | (p.2 : ℝ) * s ≤ z.im} :=
    measurableSet_le measurable_const Complex.measurable_im
  have h4 : MeasurableSet {z : ℂ | z.im < ((p.2 : ℝ) + 1) * s} :=
    measurableSet_lt Complex.measurable_im measurable_const
  have heq : dGridSq s p =
      ({z : ℂ | (p.1 : ℝ) * s ≤ z.re} ∩ {z : ℂ | z.re < ((p.1 : ℝ) + 1) * s}) ∩
      ({z : ℂ | (p.2 : ℝ) * s ≤ z.im} ∩ {z : ℂ | z.im < ((p.2 : ℝ) + 1) * s}) := by
    ext z; simp [dGridSq, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter (h3.inter h4)

private lemma mem_dGridSq_floor {s : ℝ} (hs : 0 < s) (z : ℂ) :
    z ∈ dGridSq s (⌊z.re / s⌋, ⌊z.im / s⌋) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hs).mp (Int.floor_le (z.re / s))
  · exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (z.re / s))
  · exact (le_div_iff₀ hs).mp (Int.floor_le (z.im / s))
  · exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (z.im / s))

private lemma volume_dGridSq_le {s : ℝ} (hs : 0 < s) (p : ℤ × ℤ) :
    volume (dGridSq s p) ≤ ENNReal.ofReal (Real.pi * s ^ 2) := by
  let w : ℂ := ⟨((p.1 : ℝ) + 1 / 2) * s, ((p.2 : ℝ) + 1 / 2) * s⟩
  have hsub : dGridSq s p ⊆ ball w s := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq]
    have hre : |z.re - w.re| ≤ s / 2 := by
      rw [abs_le]; dsimp only [w]; constructor <;> linarith [hz.1, hz.2.1]
    have him : |z.im - w.im| ≤ s / 2 := by
      rw [abs_le]; dsimp only [w]; constructor <;> linarith [hz.2.2.1, hz.2.2.2]
    have hsq : ‖z - w‖ ^ 2 < s ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (z - w).re = z.re - w.re := Complex.sub_re z w
      have h2 : (z - w).im = z.im - w.im := Complex.sub_im z w
      rw [h1, h2]
      have hr2 : (z.re - w.re) ^ 2 ≤ (s / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      have hi2 : (z.im - w.im) ^ 2 ≤ (s / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      nlinarith
    nlinarith [norm_nonneg (z - w)]
  calc volume (dGridSq s p)
      ≤ volume (ball w s) := measure_mono hsub
    _ = ENNReal.ofReal s ^ 2 * ↑NNReal.pi := Complex.volume_ball w s
    _ = ENNReal.ofReal (Real.pi * s ^ 2) := by
        rw [← ENNReal.ofReal_pow hs.le, mul_comm,
          show (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi from by
            rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl,
          ← ENNReal.ofReal_mul Real.pi_pos.le]

/-- Dyadic radius scale index of a component `U` relative to `1024 * a₀`. -/
private noncomputable def dyadicLevelDisk (a₀ : ℝ) (U : ↑components) : ℕ :=
  Nat.floor (Real.logb 2 (1024 * a₀ * jac U))

private lemma dyadicLevelDisk_bounds {a₀ : ℝ} (_ha₀ : 0 < a₀) {U : ↑components}
    (hU : (jac U)⁻¹ ≤ 1024 * a₀) :
    1024 * a₀ * (2⁻¹ : ℝ) ^ (dyadicLevelDisk a₀ U + 1) < (jac U)⁻¹ ∧
    (jac U)⁻¹ ≤ 1024 * a₀ * (2⁻¹ : ℝ) ^ (dyadicLevelDisk a₀ U) := by
  have hjac := jac_pos U
  set x : ℝ := 1024 * a₀ * jac U
  have hx1 : 1 ≤ x := by
    dsimp only [x]
    have h := mul_le_mul_of_nonneg_right hU hjac.le
    rwa [inv_mul_cancel₀ hjac.ne'] at h
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  set k : ℕ := dyadicLevelDisk a₀ U
  have hk_le : (k : ℝ) ≤ Real.logb 2 x := Nat.floor_le hlog_nn
  have hk_lt : Real.logb 2 x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2k_le : (2 : ℝ) ^ k ≤ x := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      _ = x := Real.rpow_logb (by norm_num) (by norm_num) hx_pos
  have hx_lt : x < (2 : ℝ) ^ (k + 1) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb (by norm_num) (by norm_num) hx_pos).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk_lt
      _ = (2 : ℝ) ^ (k + 1) := by
          rw [← Nat.cast_add_one, Real.rpow_natCast]
  constructor
  · rw [inv_pow, mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))]
    rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity)]
    have hmul : 1024 * a₀ < (jac U)⁻¹ * (2 : ℝ) ^ (k + 1) := by
      have := mul_lt_mul_of_pos_right hx_lt (inv_pos.mpr hjac)
      dsimp only [x] at this
      rwa [mul_assoc, mul_inv_cancel₀ hjac.ne', mul_one, mul_comm ((2 : ℝ) ^ (k + 1))] at this
    linarith
  · rw [inv_pow, le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have := mul_le_mul_of_nonneg_right h2k_le (inv_pos.mpr hjac).le
    dsimp only [x] at this
    rwa [mul_assoc, mul_inv_cancel₀ hjac.ne', mul_one, mul_comm ((2 : ℝ) ^ k)] at this

/-! ### Section 1: Cells 1 & 2 — Log-Free Disk-Window Budget Tonelli Dyadic-Grid Master Theorem -/

/-- Single-scale log-free disk-window crowding predicate at 16-adic scale `r_n = r₀ * 16⁻ⁿ`:
requires NO lower-annulus distance bound `r_n / 4 < dist c z` (allowing `c` arbitrarily close to
component centers as in Cell 1 `StrictInteriorMacroscopicWindowPeer`), only `dist c (central U) < 4 * r_n`,
`(jac U)⁻¹ ≤ 24 * r_n`, count `1 ≤ m ≤ C₁ * B n`, and L¹ window-scale ratio sum
`1 / (4 * C₀) ≤ ∑ i, (r_n * jac (V i))⁻¹`. -/
@[expose] public def HasDiskWindowBudgetAt (B : ℕ → ℕ) (C₀ r₀ : ℝ) (C₁ : ℕ) (c : ℂ) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (V : Fin m → ↑components),
    let rn : ℝ := r₀ * ((16 : ℝ)⁻¹) ^ n
    1 ≤ m ∧ m ≤ C₁ * B n ∧
    Function.Injective V ∧
    (∀ i : Fin m, dist c (central (V i)).val < 4 * rn ∧ (jac (V i))⁻¹ ≤ 24 * rn) ∧
    1 / (4 * C₀) ≤ ∑ i : Fin m, (rn * jac (V i))⁻¹

/-- Fixed-parameter single-scale slice for `HasDiskWindowBudgetAt`. -/
private def diskBudgetSliceAt (B : ℕ → ℕ) (R N₀ : ℕ) (j : ℤ) (n : ℕ) : Set ℂ :=
  {c : ℂ | ‖c‖ < (R : ℝ) ∧
    ∃ (C₀ r₀ : ℝ) (C₁ : ℕ),
      1 ≤ C₀ ∧ C₀ ≤ (N₀ + 1 : ℝ) ∧
      (16 : ℝ) ^ j ≤ r₀ ∧ r₀ < (16 : ℝ) ^ (j + 1) ∧
      1 ≤ C₁ ∧ C₁ ≤ N₀ + 1 ∧
      HasDiskWindowBudgetAt B C₀ r₀ C₁ c n}

set_option maxHeartbeats 800000 in
/-- Core Tonelli dyadic-grid summability on a fixed parameter slice `(R, N₀, j)`. -/
private lemma ae_diskBudgetSlice_summable {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n)
    (R N₀ : ℕ) (j : ℤ) :
    ∀ᵐ c ∂volume,
      (∑' n : ℕ, (diskBudgetSliceAt B R N₀ j n).indicator
        (fun _ => ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹)) c) ≠ ⊤ := by
  set a₀ : ℝ := (16 : ℝ) ^ j
  have ha₀ : 0 < a₀ := zpow_pos (by norm_num) j
  set C₀m : ℝ := (N₀ + 1 : ℝ)
  have hC₀m : 1 ≤ C₀m := by dsimp only [C₀m]; linarith
  set C₁m : ℕ := N₀ + 1
  have hC₁m : 1 ≤ C₁m := Nat.succ_le_succ (Nat.zero_le N₀)
  set c_const : ℝ := 1 / (256 * C₀m)
  have hc_pos : 0 < c_const := by positivity
  set γ : ℝ := 32 * (C₁m : ℝ) / c_const
  have hγ_ge : 1 ≤ γ := by
    have h1 : (1 : ℝ) ≤ (C₁m : ℝ) := by exact_mod_cast hC₁m
    have h2 : c_const ≤ 1 := by
      dsimp only [c_const]; rw [div_le_one (by positivity)]; linarith
    dsimp only [γ]; rw [le_div_iff₀ hc_pos]; linarith
  have hγ_pos : 0 < γ := by linarith
  -- Scale-binned component area sum A k = ∑'_{U : dyadicLevelDisk a₀ U = k} (jac U)⁻²
  let A : ℕ → ℝ := fun k =>
    ∑' U : ↑components,
      if dyadicLevelDisk a₀ U = k ∧ (jac U)⁻¹ ≤ 1024 * a₀ then ((jac U) ^ 2)⁻¹ else 0
  have hA_nn : ∀ k, 0 ≤ A k := fun k =>
    tsum_nonneg fun U => by split_ifs <;> positivity
  have hA_sum_bound : ∀ M : ℕ, ∑ k ∈ Finset.range M, A k ≤ ∑' U : ↑components, ((jac U) ^ 2)⁻¹ := by
    intro M
    have hsumm_k : ∀ k ∈ Finset.range M,
        Summable (fun U : ↑components =>
          if dyadicLevelDisk a₀ U = k ∧ (jac U)⁻¹ ≤ 1024 * a₀ then ((jac U) ^ 2)⁻¹ else 0) := by
      intro k _
      refine Summable.of_nonneg_of_le (fun U => by split_ifs <;> positivity) (fun U => ?_)
        summable_inv_jac_sq'
      split_ifs <;> [exact le_rfl; positivity]
    rw [← Summable.tsum_finsetSum hsumm_k]
    refine Summable.tsum_le_tsum (fun U => ?_) (summable_sum hsumm_k) summable_inv_jac_sq'
    by_cases hU : (jac U)⁻¹ ≤ 1024 * a₀
    · by_cases hk : dyadicLevelDisk a₀ U < M
      · have heq : ∑ k ∈ Finset.range M,
            (if dyadicLevelDisk a₀ U = k ∧ (jac U)⁻¹ ≤ 1024 * a₀ then ((jac U) ^ 2)⁻¹ else 0) =
            ((jac U) ^ 2)⁻¹ := by
          rw [Finset.sum_eq_single (dyadicLevelDisk a₀ U)]
          · simp [hU]
          · intro b _ hb; simp [hb.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
        rw [heq]
      · have heq : ∑ k ∈ Finset.range M,
            (if dyadicLevelDisk a₀ U = k ∧ (jac U)⁻¹ ≤ 1024 * a₀ then ((jac U) ^ 2)⁻¹ else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk' => ?_
          have hne : dyadicLevelDisk a₀ U ≠ k := by
            intro h; exact hk (h ▸ Finset.mem_range.mp hk')
          simp [hne]
        rw [heq]; positivity
    · have heq : ∑ k ∈ Finset.range M,
          (if dyadicLevelDisk a₀ U = k ∧ (jac U)⁻¹ ≤ 1024 * a₀ then ((jac U) ^ 2)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => by simp [hU]
      rw [heq]; positivity
  -- Cutoff level d n = ⌈log₂(γ * env n)⌉ and K n = 4n + d n
  let d : ℕ → ℕ := fun n => Nat.ceil (Real.logb 2 (γ * shellBudgetEnvelope B n))
  let K : ℕ → ℕ := fun n => 4 * n + d n
  have hlog_nn : ∀ n, 0 ≤ Real.logb 2 (γ * shellBudgetEnvelope B n) := by
    intro n
    have h1 : (1 : ℝ) ≤ shellBudgetEnvelope B n := by
      have : (1 : ℝ) ≤ (B n : ℝ) := by exact_mod_cast hB1 n
      linarith [shellBudgetEnvelope_ge_self B n]
    exact Real.logb_nonneg (by norm_num) (by nlinarith)
  have h2d_ge : ∀ n, γ * shellBudgetEnvelope B n ≤ (2 : ℝ) ^ (d n) := by
    intro n
    have hpos : 0 < γ * shellBudgetEnvelope B n := mul_pos hγ_pos (shellBudgetEnvelope_pos hB1 n)
    calc γ * shellBudgetEnvelope B n
        = (2 : ℝ) ^ Real.logb 2 (γ * shellBudgetEnvelope B n) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2 : ℝ) ^ ((d n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ (d n) := Real.rpow_natCast 2 (d n)
  have h2d_le : ∀ n, (2 : ℝ) ^ (d n) ≤ 2 * γ * shellBudgetEnvelope B n := by
    intro n
    have hpos : 0 < γ * shellBudgetEnvelope B n := mul_pos hγ_pos (shellBudgetEnvelope_pos hB1 n)
    have hceil_lt : (d n : ℝ) < Real.logb 2 (γ * shellBudgetEnvelope B n) + 1 :=
      Nat.ceil_lt_add_one (hlog_nn n)
    calc (2 : ℝ) ^ (d n) = (2 : ℝ) ^ (d n : ℝ) := (Real.rpow_natCast 2 (d n)).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (γ * shellBudgetEnvelope B n) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_lt.le
      _ = (2 : ℝ) ^ Real.logb 2 (γ * shellBudgetEnvelope B n) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = γ * shellBudgetEnvelope B n * 2 := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_one]
      _ = 2 * γ * shellBudgetEnvelope B n := by ring
  have hK_strict : StrictMono K := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hpos0 : 0 < γ * shellBudgetEnvelope B n := mul_pos hγ_pos (shellBudgetEnvelope_pos hB1 n)
    have hdiv8 : γ * shellBudgetEnvelope B n / 8 ≤ γ * shellBudgetEnvelope B (n + 1) := by
      have := mul_le_mul_of_nonneg_left (shellBudgetEnvelope_div_eight_le_succ B n) hγ_pos.le
      rwa [← mul_div_assoc] at this
    have hlog_step : Real.logb 2 (γ * shellBudgetEnvelope B n) - 3 ≤
        Real.logb 2 (γ * shellBudgetEnvelope B (n + 1)) := by
      have h8 : Real.logb 2 (γ * shellBudgetEnvelope B n / 8) =
          Real.logb 2 (γ * shellBudgetEnvelope B n) - 3 := by
        rw [Real.logb_div hpos0.ne' (by norm_num : (8 : ℝ) ≠ 0)]
        have : Real.logb 2 (8 : ℝ) = 3 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]; ring
        linarith
      rw [← h8]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv8
    have hd_step : d n ≤ d (n + 1) + 3 := by
      rw [Nat.ceil_le]; push_cast
      linarith [Nat.le_ceil (Real.logb 2 (γ * shellBudgetEnvelope B (n + 1)))]
    dsimp only [K]; omega
  -- Construct measurable finite grid-union covers U_n ⊇ diskBudgetSliceAt B R N₀ j n
  let s_of : ℕ → ℝ := fun n => 64 * a₀ * ((16 : ℝ)⁻¹) ^ n
  let M_of : ℕ → ℤ := fun n => ⌈(R : ℝ) / s_of n⌉ + 1
  let box_of : ℕ → Finset (ℤ × ℤ) := fun n =>
    Finset.Icc (-M_of n) (M_of n) ×ˢ Finset.Icc (-M_of n) (M_of n)
  let G_of : ℕ → Finset (ℤ × ℤ) := fun n =>
    (box_of n).filter fun p => (dGridSq (s_of n) p ∩ diskBudgetSliceAt B R N₀ j n).Nonempty
  let U_of : ℕ → Set ℂ := fun n => ⋃ p ∈ G_of n, dGridSq (s_of n) p
  have hU_meas : ∀ n, MeasurableSet (U_of n) := fun n =>
    Finset.measurableSet_biUnion (G_of n) fun p _ => measurableSet_dGridSq (s_of n) p
  have hU_cover : ∀ n, diskBudgetSliceAt B R N₀ j n ⊆ U_of n := by
    intro n c hc
    have hs_pos : 0 < s_of n := by dsimp only [s_of]; positivity
    let p : ℤ × ℤ := (⌊c.re / s_of n⌋, ⌊c.im / s_of n⌋)
    have hcp : c ∈ dGridSq (s_of n) p := mem_dGridSq_floor hs_pos c
    have hbox : p ∈ box_of n := by
      have hnorm : ‖c‖ < (R : ℝ) := hc.1
      have hre_div : |c.re / s_of n| < (R : ℝ) / s_of n := by
        rw [abs_div, abs_of_pos hs_pos]
        exact div_lt_div_of_pos_right ((Complex.abs_re_le_norm c).trans_lt hnorm) hs_pos
      have him_div : |c.im / s_of n| < (R : ℝ) / s_of n := by
        rw [abs_div, abs_of_pos hs_pos]
        exact div_lt_div_of_pos_right ((Complex.abs_im_le_norm c).trans_lt hnorm) hs_pos
      have hbound : ∀ t : ℝ, |t| < (R : ℝ) / s_of n → -M_of n ≤ ⌊t⌋ ∧ ⌊t⌋ ≤ M_of n := by
        intro t ht
        have h1 : t < (R : ℝ) / s_of n := (le_abs_self t).trans_lt ht
        have h2 : -((R : ℝ) / s_of n) < t := by linarith [(neg_le_abs t).trans_lt ht]
        constructor
        · have hlt : ((-M_of n : ℤ) : ℝ) < t := by
            push_cast [M_of]; linarith [Int.le_ceil ((R : ℝ) / s_of n)]
          exact Int.le_floor.mpr hlt.le
        · have hle : ⌊t⌋ ≤ ⌈(R : ℝ) / s_of n⌉ :=
            Int.floor_le_iff.mpr (by linarith [Int.le_ceil ((R : ℝ) / s_of n)])
          dsimp only [M_of]; omega
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨hbound _ hre_div, hbound _ him_div⟩
    exact mem_biUnion (Finset.mem_filter.mpr ⟨hbox, ⟨c, hcp, hc⟩⟩) hcp
  have hU_fin : ∀ n, volume (U_of n) ≠ ⊤ := by
    intro n
    have hs_pos : 0 < s_of n := by dsimp only [s_of]; positivity
    have hle : volume (U_of n) ≤ ((G_of n).card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * (s_of n) ^ 2) := by
      calc volume (U_of n)
          ≤ ∑ p ∈ G_of n, volume (dGridSq (s_of n) p) := measure_biUnion_finset_le (G_of n) _
        _ ≤ ∑ _p ∈ G_of n, ENNReal.ofReal (Real.pi * (s_of n) ^ 2) :=
            Finset.sum_le_sum fun p _ => volume_dGridSq_le hs_pos p
        _ = ((G_of n).card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * (s_of n) ^ 2) := by
            simp [nsmul_eq_mul]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hle
  -- Per-scale bound on volume.real (U_of n)
  have hscale_bound : ∀ n : ℕ,
      (c_const / (4 * Real.pi * γ)) * volume.real (U_of n) * (shellBudgetEnvelope B n)⁻¹ ≤
        (9 / 8 : ℝ) * ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k := by
    intro n
    set s : ℝ := s_of n
    have hs_pos : 0 < s := by dsimp only [s, s_of]; positivity
    set G : Finset (ℤ × ℤ) := G_of n
    have hvol_G : volume.real (U_of n) ≤ Real.pi * (G.card : ℝ) * s ^ 2 := by
      have h1 : volume (U_of n) ≤ ∑ p ∈ G, volume (dGridSq s p) :=
        measure_biUnion_finset_le G _
      have h2 : ∑ p ∈ G, volume (dGridSq s p) ≤ (G.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * s ^ 2) := by
        calc ∑ p ∈ G, volume (dGridSq s p)
            ≤ ∑ _p ∈ G, ENNReal.ofReal (Real.pi * s ^ 2) :=
              Finset.sum_le_sum fun p _ => volume_dGridSq_le hs_pos p
          _ = (G.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * s ^ 2) := by simp [nsmul_eq_mul]
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (h1.trans h2)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at htr
      rw [Measure.real]; linarith
    have hsq_bound : ∀ p : ℤ × ℤ, p ∈ G →
        ∃ (S_p : Finset ↑components),
          (∀ U ∈ S_p, dyadicLevelDisk a₀ U ∈ Finset.Icc (4 * n) (K n) ∧
            (jac U)⁻¹ ≤ 1024 * a₀ ∧
            ⌊(central U).val.re / s⌋ - 1 ≤ p.1 ∧ p.1 ≤ ⌊(central U).val.re / s⌋ + 1 ∧
            ⌊(central U).val.im / s⌋ - 1 ≤ p.2 ∧ p.2 ≤ ⌊(central U).val.im / s⌋ + 1) ∧
          (c_const / 2) * s ^ 2 ≤
            ∑ k ∈ Finset.Icc (4 * n) (K n),
              ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) *
                ∑ U ∈ S_p.filter (fun U => dyadicLevelDisk a₀ U = k), ((jac U) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨c, hcp, hcE⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨_, C₀, r₀, C₁, hC₀_ge, hC₀_le, hr₀_ge, hr₀_lt, hC₁_ge, hC₁_le,
        m, V, hm1, hmB, hinj, hV_bd, hlower⟩ := hcE
      set rn : ℝ := r₀ * ((16 : ℝ)⁻¹) ^ n
      have hrn_ge : s / 64 ≤ rn := by
        dsimp only [s, s_of, rn, a₀]
        have h1 : (64 * (16 : ℝ) ^ j * ((16 : ℝ)⁻¹) ^ n) / 64 = (16 : ℝ) ^ j * ((16 : ℝ)⁻¹) ^ n := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_right hr₀_ge (by positivity)
      have hrn_lt : 4 * rn < s := by
        dsimp only [s, s_of, rn, a₀]
        have h16 : (16 : ℝ) ^ (j + 1) = 16 * (16 : ℝ) ^ j := by
          rw [zpow_add_one₀ (by norm_num : (16 : ℝ) ≠ 0), mul_comm]
        have : r₀ < 16 * (16 : ℝ) ^ j := by linarith
        nlinarith [pow_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 16)) n]
      have hrn_pos : 0 < rn := by linarith
      have h16s_eq : 16 * s = 1024 * a₀ * (2⁻¹ : ℝ) ^ (4 * n) := by
        dsimp only [s, s_of]
        have hpow : ((16 : ℝ)⁻¹) ^ n = (2⁻¹ : ℝ) ^ (4 * n) := by
          rw [pow_mul]; congr 1; norm_num
        rw [hpow]; ring
      have h16s_le : 16 * s ≤ 1024 * a₀ := by
        rw [h16s_eq]
        have hle : (2⁻¹ : ℝ) ^ (4 * n) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        nlinarith
      have hV_jac : ∀ i : Fin m, (jac (V i))⁻¹ ≤ 16 * s := fun i => by
        have h1 := (hV_bd i).2; linarith
      -- Lower bound on ∑ i, (jac (V i))⁻¹ ≥ c_const * s
      have hsum_rho : c_const * s ≤ ∑ i : Fin m, (jac (V i))⁻¹ := by
        have h1 : 1 / (4 * C₀m) ≤ ∑ i : Fin m, (rn * jac (V i))⁻¹ := by
          have hle : 1 / (4 * C₀m) ≤ 1 / (4 * C₀) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          exact hle.trans hlower
        have h2 : ∑ i : Fin m, (rn * jac (V i))⁻¹ = rn⁻¹ * ∑ i : Fin m, (jac (V i))⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [mul_inv]
        rw [h2] at h1
        have h3 : rn * (1 / (4 * C₀m)) ≤ ∑ i : Fin m, (jac (V i))⁻¹ := by
          have := mul_le_mul_of_nonneg_left h1 hrn_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hrn_pos.ne', one_mul] at this
        have h4 : c_const * s = (s / 64) * (1 / (4 * C₀m)) := by
          dsimp only [c_const]; field_simp; ring
        have h5 : (s / 64) * (1 / (4 * C₀m)) ≤ rn * (1 / (4 * C₀m)) :=
          mul_le_mul_of_nonneg_right hrn_ge (by positivity)
        linarith
      let H_idx : Finset (Fin m) :=
        Finset.univ.filter fun i => dyadicLevelDisk a₀ (V i) ≤ K n
      let T_idx : Finset (Fin m) :=
        Finset.univ.filter fun i => ¬(dyadicLevelDisk a₀ (V i) ≤ K n)
      have htail_le : ∑ i ∈ T_idx, (jac (V i))⁻¹ ≤ (c_const / 2) * s := by
        have hterm_T : ∀ i ∈ T_idx, (jac (V i))⁻¹ ≤ 16 * s * (2⁻¹ : ℝ) ^ (d n + 1) := by
          intro i hi
          have hgt : K n + 1 ≤ dyadicLevelDisk a₀ (V i) := by
            have := (Finset.mem_filter.mp hi).2; omega
          have hle_1024 : (jac (V i))⁻¹ ≤ 1024 * a₀ := (hV_jac i).trans h16s_le
          have hbd := (dyadicLevelDisk_bounds ha₀ hle_1024).2
          have hpow_le : (2⁻¹ : ℝ) ^ (dyadicLevelDisk a₀ (V i)) ≤ (2⁻¹ : ℝ) ^ (K n + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hgt
          calc (jac (V i))⁻¹
              ≤ 1024 * a₀ * (2⁻¹ : ℝ) ^ (dyadicLevelDisk a₀ (V i)) := hbd
            _ ≤ 1024 * a₀ * (2⁻¹ : ℝ) ^ (K n + 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = 16 * s * (2⁻¹ : ℝ) ^ (d n + 1) := by
                rw [h16s_eq]; dsimp only [K]
                rw [show 4 * n + d n + 1 = 4 * n + (d n + 1) by omega, pow_add]; ring
        calc ∑ i ∈ T_idx, (jac (V i))⁻¹
            ≤ ∑ _i ∈ T_idx, (16 * s * (2⁻¹ : ℝ) ^ (d n + 1)) := Finset.sum_le_sum hterm_T
          _ = (T_idx.card : ℝ) * (16 * s * (2⁻¹ : ℝ) ^ (d n + 1)) := by simp [nsmul_eq_mul]
          _ ≤ (C₁m : ℝ) * shellBudgetEnvelope B n * (16 * s * (2⁻¹ : ℝ) ^ (d n + 1)) := by
              have hcard : (T_idx.card : ℝ) ≤ (C₁m : ℝ) * shellBudgetEnvelope B n := by
                have h1 : T_idx.card ≤ m := (Finset.card_le_univ _).trans (by simp)
                have h2 : m ≤ C₁m * B n := hmB.trans (Nat.mul_le_mul_right _ hC₁_le)
                have h3 : (T_idx.card : ℝ) ≤ (C₁m : ℝ) * (B n : ℝ) := by exact_mod_cast (h1.trans h2)
                exact h3.trans (mul_le_mul_of_nonneg_left (shellBudgetEnvelope_ge_self B n) (by positivity))
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ (c_const / 2) * s := by
              have h2d := h2d_ge n
              rw [inv_pow, pow_succ]
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d n) * 2 := by positivity
              rw [show (C₁m : ℝ) * shellBudgetEnvelope B n * (16 * s * ((2 : ℝ) ^ (d n) * 2)⁻¹) =
                  ((C₁m : ℝ) * shellBudgetEnvelope B n * 16 * s) / ((2 : ℝ) ^ (d n) * 2) by ring]
              rw [div_le_iff₀ h2pos]
              have hγ_eq : c_const * γ = 32 * (C₁m : ℝ) := by
                dsimp only [γ]; field_simp [hc_pos.ne']
              have hmul := mul_le_mul_of_nonneg_left h2d (by positivity : (0 : ℝ) ≤ c_const * s)
              have h1 : (C₁m : ℝ) * shellBudgetEnvelope B n * 16 * s ≤
                  c_const * s * (γ * shellBudgetEnvelope B n) := by
                have heq : c_const * s * (γ * shellBudgetEnvelope B n) =
                    (c_const * γ) * shellBudgetEnvelope B n * s := by ring
                rw [heq, hγ_eq]
                have henv_nn : 0 ≤ shellBudgetEnvelope B n := (shellBudgetEnvelope_pos hB1 n).le
                have hprod : 0 ≤ (C₁m : ℝ) * shellBudgetEnvelope B n * s := by positivity
                linarith
              have h2 : c_const * s * (2 : ℝ) ^ (d n) = (c_const / 2) * s * ((2 : ℝ) ^ (d n) * 2) := by
                ring
              linarith
      have hhead_ge : (c_const / 2) * s ≤ ∑ i ∈ H_idx, (jac (V i))⁻¹ := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin m => dyadicLevelDisk a₀ (V i) ≤ K n)
          (fun i : Fin m => (jac (V i))⁻¹)).symm
        change ∑ i : Fin m, (jac (V i))⁻¹ =
          (∑ i ∈ H_idx, (jac (V i))⁻¹) + (∑ i ∈ T_idx, (jac (V i))⁻¹) at hsplit
        linarith
      let S_p : Finset ↑components := H_idx.image V
      refine ⟨S_p, ?_, ?_⟩
      · intro U hU
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hU
        have hk_le : dyadicLevelDisk a₀ (V i) ≤ K n := (Finset.mem_filter.mp hi).2
        have hle_16s : (jac (V i))⁻¹ ≤ 16 * s := hV_jac i
        have hle_1024 : (jac (V i))⁻¹ ≤ 1024 * a₀ := hle_16s.trans h16s_le
        have hjac_pos := jac_pos (V i)
        have h4n_le : 4 * n ≤ dyadicLevelDisk a₀ (V i) := by
          have hge : (2 : ℝ) ^ (4 * n) ≤ 1024 * a₀ * jac (V i) := by
            have h1 : (jac (V i))⁻¹ ≤ 1024 * a₀ * (2⁻¹ : ℝ) ^ (4 * n) := by rwa [← h16s_eq]
            rw [inv_pow] at h1
            have h2 := mul_le_mul_of_nonneg_right h1 hjac_pos.le
            rw [inv_mul_cancel₀ hjac_pos.ne'] at h2
            have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * n))
            have h4 : (2 : ℝ) ^ (4 * n) * (1024 * a₀ * ((2 : ℝ) ^ (4 * n))⁻¹ * jac (V i)) =
                1024 * a₀ * jac (V i) := by
              have hne : ((2 : ℝ) ^ (4 * n)) ≠ 0 := by positivity
              field_simp [hne]
            linarith
          have hlog_ge : ((4 * n : ℕ) : ℝ) ≤ Real.logb 2 (1024 * a₀ * jac (V i)) := by
            calc ((4 * n : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 * n)) := by
                  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
              _ ≤ Real.logb 2 (1024 * a₀ * jac (V i)) :=
                  Real.logb_le_logb_of_le (by norm_num) (by positivity) hge
          exact Nat.le_floor hlog_ge
        have hdist_lt_s : dist c (central (V i)).val < s := (hV_bd i).1.trans hrn_lt
        have hre_diff : |c.re - (central (V i)).val.re| < s := by
          have := Complex.abs_re_le_norm (c - (central (V i)).val)
          rw [Complex.sub_re] at this
          rw [Complex.dist_eq] at hdist_lt_s
          exact this.trans_lt hdist_lt_s
        have him_diff : |c.im - (central (V i)).val.im| < s := by
          have := Complex.abs_im_le_norm (c - (central (V i)).val)
          rw [Complex.sub_im] at this
          rw [Complex.dist_eq] at hdist_lt_s
          exact this.trans_lt hdist_lt_s
        have hnbr : ∀ (a b : ℝ) (q : ℤ), (q : ℝ) * s ≤ a → a < ((q : ℝ) + 1) * s → |a - b| < s →
            ⌊b / s⌋ - 1 ≤ q ∧ q ≤ ⌊b / s⌋ + 1 := by
          intro a b q hqa hqb hab
          have hab' := abs_lt.mp hab
          have hfl_le : (⌊b / s⌋ : ℝ) ≤ b / s := Int.floor_le (b / s)
          have hlt_fl : b / s < (⌊b / s⌋ : ℝ) + 1 := Int.lt_floor_add_one (b / s)
          have hb_lo : (⌊b / s⌋ : ℝ) * s ≤ b := (le_div_iff₀ hs_pos).mp hfl_le
          have hb_hi : b < ((⌊b / s⌋ : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp hlt_fl
          constructor
          · have h1 : ((⌊b / s⌋ : ℝ) - 2) * s < (q : ℝ) * s := by nlinarith
            have h2 : (⌊b / s⌋ : ℝ) - 2 < (q : ℝ) := by nlinarith
            have h3 : ⌊b / s⌋ - 2 < q := by exact_mod_cast h2
            omega
          · have h1 : (q : ℝ) * s < ((⌊b / s⌋ : ℝ) + 2) * s := by nlinarith
            have h2 : (q : ℝ) < (⌊b / s⌋ : ℝ) + 2 := by nlinarith
            have h3 : q < ⌊b / s⌋ + 2 := by exact_mod_cast h2
            omega
        have hre_n := hnbr c.re (central (V i)).val.re p.1 hcp.1 hcp.2.1 hre_diff
        have him_n := hnbr c.im (central (V i)).val.im p.2 hcp.2.2.1 hcp.2.2.2 him_diff
        exact ⟨Finset.mem_Icc.mpr ⟨h4n_le, hk_le⟩, hle_1024, hre_n.1, hre_n.2, him_n.1, him_n.2⟩
      · have hsum_Sp : (c_const / 2) * s ^ 2 ≤ ∑ U ∈ S_p, s * (jac U)⁻¹ := by
          have h1 : (c_const / 2) * s ^ 2 ≤ s * ∑ i ∈ H_idx, (jac (V i))⁻¹ := by
            have := mul_le_mul_of_nonneg_left hhead_ge hs_pos.le
            linarith
          have h2 : ∑ i ∈ H_idx, (jac (V i))⁻¹ = ∑ U ∈ S_p, (jac U)⁻¹ :=
            (Finset.sum_image (f := fun U => (jac U)⁻¹) (fun a _ b _ h => hinj h)).symm
          rw [h2, Finset.mul_sum] at h1
          exact h1
        have hpart : ∑ U ∈ S_p, s * (jac U)⁻¹ =
            ∑ k ∈ Finset.Icc (4 * n) (K n),
              ∑ U ∈ S_p.filter (fun U => dyadicLevelDisk a₀ U = k), s * (jac U)⁻¹ := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := dyadicLevelDisk a₀) (t := Finset.Icc (4 * n) (K n))]
          intro U hU
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hU
          have hk_le : dyadicLevelDisk a₀ (V i) ≤ K n := (Finset.mem_filter.mp hi).2
          have hle_16s : (jac (V i))⁻¹ ≤ 16 * s := hV_jac i
          have hjac_pos := jac_pos (V i)
          have h4n_le : 4 * n ≤ dyadicLevelDisk a₀ (V i) := by
            have hge : (2 : ℝ) ^ (4 * n) ≤ 1024 * a₀ * jac (V i) := by
              have h1 : (jac (V i))⁻¹ ≤ 1024 * a₀ * (2⁻¹ : ℝ) ^ (4 * n) := by rwa [← h16s_eq]
              rw [inv_pow] at h1
              have h2 := mul_le_mul_of_nonneg_right h1 hjac_pos.le
              rw [inv_mul_cancel₀ hjac_pos.ne'] at h2
              have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * n))
              have h4 : (2 : ℝ) ^ (4 * n) * (1024 * a₀ * ((2 : ℝ) ^ (4 * n))⁻¹ * jac (V i)) =
                  1024 * a₀ * jac (V i) := by
                have hne : ((2 : ℝ) ^ (4 * n)) ≠ 0 := by positivity
                field_simp [hne]
              linarith
            exact Nat.le_floor (by
              calc ((4 * n : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 * n)) := by
                    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
                _ ≤ Real.logb 2 (1024 * a₀ * jac (V i)) :=
                    Real.logb_le_logb_of_le (by norm_num) (by positivity) hge)
          exact Finset.mem_Icc.mpr ⟨h4n_le, hk_le⟩
        rw [hpart] at hsum_Sp
        refine hsum_Sp.trans (Finset.sum_le_sum fun k hk => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun U hU => ?_
        have hU_Sp : U ∈ S_p := (Finset.mem_filter.mp hU).1
        have hU_k : dyadicLevelDisk a₀ U = k := (Finset.mem_filter.mp hU).2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU_Sp
        have hle_1024 : (jac (V i))⁻¹ ≤ 1024 * a₀ := (hV_jac i).trans h16s_le
        have hlo := (dyadicLevelDisk_bounds ha₀ hle_1024).1
        rw [hU_k] at hlo
        have h4n_k : 4 * n ≤ k := (Finset.mem_Icc.mp hk).1
        have hlo' : 16 * s * (2⁻¹ : ℝ) ^ (k + 1 - 4 * n) < (jac (V i))⁻¹ := by
          have heq : 1024 * a₀ * (2⁻¹ : ℝ) ^ (k + 1) = 16 * s * (2⁻¹ : ℝ) ^ (k + 1 - 4 * n) := by
            rw [h16s_eq, mul_assoc (1024 * a₀), ← pow_add, show 4 * n + (k + 1 - 4 * n) = k + 1 by omega]
          exact heq ▸ hlo
        have hs_le : s ≤ ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (jac (V i))⁻¹ := by
          rw [inv_pow] at hlo'
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1 - 4 * n) := by positivity
          have h1 := mul_lt_mul_of_pos_right hlo' h2pos
          have h2 : 16 * s * ((2 : ℝ) ^ (k + 1 - 4 * n))⁻¹ * (2 : ℝ) ^ (k + 1 - 4 * n) = 16 * s := by
            field_simp [h2pos.ne']
          rw [h2] at h1
          have h3 : 16 * s ≤ (jac (V i))⁻¹ * (2 : ℝ) ^ (k + 1 - 4 * n) := h1.le
          have h4 : ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (jac (V i))⁻¹ =
              ((jac (V i))⁻¹ * (2 : ℝ) ^ (k + 1 - 4 * n)) / 16 := by ring
          rw [h4, le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
          linarith
        have hjac_pos := jac_pos (V i)
        calc s * (jac (V i))⁻¹
            ≤ (((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (jac (V i))⁻¹) * (jac (V i))⁻¹ :=
              mul_le_mul_of_nonneg_right hs_le (by positivity)
          _ = ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * ((jac (V i)) ^ 2)⁻¹ := by
              rw [mul_assoc, ← mul_inv, ← sq]
    -- Sum over p ∈ G with multiplicity ≤ 9
    choose S hS_prop hS_bound using hsq_bound
    have hsum_G : (c_const / 2) * (G.card : ℝ) * s ^ 2 ≤
        ∑ k ∈ Finset.Icc (4 * n) (K n), ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (9 * A k) := by
      have h1 : (c_const / 2) * (G.card : ℝ) * s ^ 2 ≤
          ∑ p ∈ G.attach, ∑ k ∈ Finset.Icc (4 * n) (K n),
            ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) *
              ∑ U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k), ((jac U) ^ 2)⁻¹ := by
        calc (c_const / 2) * (G.card : ℝ) * s ^ 2
            = ∑ _p ∈ G.attach, ((c_const / 2) * s ^ 2) := by simp [nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun p _ => hS_bound p.1 p.2
      rw [Finset.sum_comm] at h1
      refine h1.trans (Finset.sum_le_sum fun k _ => ?_)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let U_all : Finset ↑components :=
        G.attach.biUnion fun p => (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k)
      have hswap : ∑ p ∈ G.attach,
          ∑ U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k), ((jac U) ^ 2)⁻¹ =
          ∑ U ∈ U_all,
            ((G.attach.filter fun p => U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k)).card : ℝ) *
              ((jac U) ^ 2)⁻¹ := by
        calc ∑ p ∈ G.attach,
              ∑ U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k), ((jac U) ^ 2)⁻¹
            = ∑ p ∈ G.attach, ∑ U ∈ U_all,
                if U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k) then ((jac U) ^ 2)⁻¹ else 0 := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [← Finset.sum_filter]; congr 1; ext U
                simp only [Finset.mem_filter, U_all, Finset.mem_biUnion, Finset.mem_attach, true_and]
                exact ⟨fun h => ⟨⟨p, h⟩, h⟩, fun ⟨_, h⟩ => h⟩
          _ = ∑ U ∈ U_all, ∑ p ∈ G.attach,
                if U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k) then ((jac U) ^ 2)⁻¹ else 0 :=
                Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun U _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hcard9 : ∀ U ∈ U_all,
          (G.attach.filter fun p => U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k)).card ≤ 9 := by
        intro U _
        let qx := ⌊(central U).val.re / s⌋
        let qy := ⌊(central U).val.im / s⌋
        let nbr : Finset (ℤ × ℤ) := Finset.Icc (qx - 1) (qx + 1) ×ˢ Finset.Icc (qy - 1) (qy + 1)
        have hnbr_card : nbr.card = 9 := by
          dsimp only [nbr]
          rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
          have h1 : qx + 1 + 1 - (qx - 1) = (3 : ℤ) := by ring
          have h2 : qy + 1 + 1 - (qy - 1) = (3 : ℤ) := by ring
          rw [h1, h2]; norm_num
        have hinj_sub : (G.attach.filter fun p =>
            U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k)).card ≤ nbr.card := by
          refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) (fun a _ b _ h => Subtype.ext h)
          have hmem := (Finset.mem_filter.mp hp).2
          have hU_S := (Finset.mem_filter.mp hmem).1
          have hpr := hS_prop p.1 p.2 U hU_S
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨⟨hpr.2.2.1, hpr.2.2.2.1⟩, ⟨hpr.2.2.2.2.1, hpr.2.2.2.2.2⟩⟩
        exact hinj_sub.trans_eq hnbr_card
      calc ∑ U ∈ U_all,
            ((G.attach.filter fun p => U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k)).card : ℝ) *
              ((jac U) ^ 2)⁻¹
          ≤ ∑ U ∈ U_all, (9 : ℝ) * ((jac U) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun U hU => ?_
              have h9 : ((G.attach.filter fun p =>
                  U ∈ (S p.1 p.2).filter (fun U => dyadicLevelDisk a₀ U = k)).card : ℝ) ≤ 9 := by
                exact_mod_cast hcard9 U hU
              exact mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = 9 * ∑ U ∈ U_all, ((jac U) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ 9 * A k := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hsumm_Ak : Summable (fun U : ↑components =>
                  if dyadicLevelDisk a₀ U = k ∧ (jac U)⁻¹ ≤ 1024 * a₀ then ((jac U) ^ 2)⁻¹ else 0) :=
                Summable.of_nonneg_of_le (fun U => by split_ifs <;> positivity)
                  (fun U => by split_ifs <;> [exact le_rfl; positivity]) summable_inv_jac_sq'
              calc ∑ U ∈ U_all, ((jac U) ^ 2)⁻¹
                  = ∑ U ∈ U_all,
                      if dyadicLevelDisk a₀ U = k ∧ (jac U)⁻¹ ≤ 1024 * a₀ then ((jac U) ^ 2)⁻¹ else 0 := by
                      refine Finset.sum_congr rfl fun U hU => ?_
                      obtain ⟨p, _, hUp⟩ := Finset.mem_biUnion.mp hU
                      have hU_S := (Finset.mem_filter.mp hUp).1
                      have hU_k := (Finset.mem_filter.mp hUp).2
                      have hU_1024 := (hS_prop p.1 p.2 U hU_S).2.1
                      simp [hU_k, hU_1024]
                _ ≤ A k :=
                      Summable.sum_le_tsum U_all (fun U _ => by split_ifs <;> positivity) hsumm_Ak
    have hvol_comb : (c_const / (2 * Real.pi)) * volume.real (U_of n) ≤
        ∑ k ∈ Finset.Icc (4 * n) (K n), ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (9 * A k) := by
      have h1 : (c_const / (2 * Real.pi)) * volume.real (U_of n) ≤ (c_const / 2) * (G.card : ℝ) * s ^ 2 := by
        have := mul_le_mul_of_nonneg_left hvol_G (by positivity : (0 : ℝ) ≤ c_const / (2 * Real.pi))
        have hrw : (c_const / (2 * Real.pi)) * (Real.pi * (G.card : ℝ) * s ^ 2) =
            (c_const / 2) * (G.card : ℝ) * s ^ 2 := by
          field_simp [Real.pi_pos.ne']
        linarith
      exact h1.trans hsum_G
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (d n) := by positivity
    have hdiv_2d := div_le_div_of_nonneg_right hvol_comb h2d_pos.le
    have hlhs : (c_const / (4 * Real.pi * γ)) * volume.real (U_of n) * (shellBudgetEnvelope B n)⁻¹ ≤
        ((c_const / (2 * Real.pi)) * volume.real (U_of n)) / (2 : ℝ) ^ (d n) := by
      have h2le := h2d_le n
      have hvol_nn : 0 ≤ volume.real (U_of n) := ENNReal.toReal_nonneg
      have henv_pos := shellBudgetEnvelope_pos hB1 n
      have heq1 : (c_const / (4 * Real.pi * γ)) * volume.real (U_of n) * (shellBudgetEnvelope B n)⁻¹ =
          ((c_const / (2 * Real.pi)) * volume.real (U_of n)) / (2 * γ * shellBudgetEnvelope B n) := by
        field_simp [Real.pi_pos.ne', hγ_pos.ne', henv_pos.ne']; ring
      rw [heq1]
      exact div_le_div_of_nonneg_left (by positivity) h2d_pos h2le
    have hrhs : (∑ k ∈ Finset.Icc (4 * n) (K n), ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (9 * A k)) / (2 : ℝ) ^ (d n) =
        (9 / 8 : ℝ) * ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h4n_k : 4 * n ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_Kn : k ≤ K n := (Finset.mem_Icc.mp hk).2
      have hexp : (2 : ℝ) ^ (k + 1 - 4 * n) / (2 : ℝ) ^ (d n) = 2 * (2⁻¹ : ℝ) ^ (K n - k) := by
        rw [inv_pow, div_eq_iff h2d_pos.ne']
        have hsum_e : (k + 1 - 4 * n) + (K n - k) = d n + 1 := by
          have hKn : K n = 4 * n + d n := rfl; omega
        have hne : ((2 : ℝ) ^ (K n - k)) ≠ 0 := by positivity
        rw [show 2 * ((2 : ℝ) ^ (K n - k))⁻¹ * (2 : ℝ) ^ (d n) =
            ((2 : ℝ) ^ (d n + 1)) / ((2 : ℝ) ^ (K n - k)) by rw [pow_succ]; field_simp [hne]]
        rw [eq_div_iff hne, ← pow_add, hsum_e]
      calc (((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (9 * A k)) / (2 : ℝ) ^ (d n)
          = (9 / 16) * ((2 : ℝ) ^ (k + 1 - 4 * n) / (2 : ℝ) ^ (d n)) * A k := by ring
        _ = (9 / 16) * (2 * (2⁻¹ : ℝ) ^ (K n - k)) * A k := by rw [hexp]
        _ = (9 / 8 : ℝ) * ((2⁻¹ : ℝ) ^ (K n - k) * A k) := by ring
    exact (hlhs.trans hdiv_2d).trans_eq hrhs
  -- Sum hscale_bound over n ∈ Finset.range N
  set C_lhs : ℝ := c_const / (4 * Real.pi * γ)
  have hC_lhs_pos : 0 < C_lhs := by positivity
  set C_rhs : ℝ := (9 / 4 : ℝ) * ∑' U : ↑components, ((jac U) ^ 2)⁻¹
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (shellBudgetEnvelope B n)⁻¹ * volume.real (U_of n) ≤ C_rhs / C_lhs := by
    intro N
    have hsum_N : C_lhs * ∑ n ∈ Finset.range N, (shellBudgetEnvelope B n)⁻¹ * volume.real (U_of n) ≤ C_rhs := by
      rw [Finset.mul_sum]
      have hstep1 : ∑ n ∈ Finset.range N, C_lhs * ((shellBudgetEnvelope B n)⁻¹ * volume.real (U_of n)) ≤
          (9 / 8 : ℝ) * ∑ n ∈ Finset.range N,
            ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have h := hscale_bound n
        have heq : C_lhs * ((shellBudgetEnvelope B n)⁻¹ * volume.real (U_of n)) =
            (c_const / (4 * Real.pi * γ)) * volume.real (U_of n) * (shellBudgetEnvelope B n)⁻¹ := by
          dsimp only [C_lhs]; ring
        linarith
      let M : ℕ := K N + 1
      have hstep2 : ∑ n ∈ Finset.range N,
            ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k ≤
          2 * ∑ k ∈ Finset.range M, A k := by
        have hsub : ∀ n ∈ Finset.range N, Finset.Icc (4 * n) (K n) ⊆ Finset.range M := by
          intro n hn k hk
          have hn_lt : n < N := Finset.mem_range.mp hn
          have hk_le : k ≤ K n := (Finset.mem_Icc.mp hk).2
          have hKn_lt : K n < K N := hK_strict hn_lt
          exact Finset.mem_range.mpr (by omega)
        have hrewrite : ∑ n ∈ Finset.range N,
              ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k =
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range M,
              if k ∈ Finset.Icc (4 * n) (K n) then (2⁻¹ : ℝ) ^ (K n - k) * A k else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [← Finset.sum_filter]
          congr 1; ext k
          simp only [Finset.mem_filter]
          exact ⟨fun hk => ⟨hsub n hn hk, hk⟩, fun hk => hk.2⟩
        rw [hrewrite, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hfac : ∑ n ∈ Finset.range N,
              (if k ∈ Finset.Icc (4 * n) (K n) then (2⁻¹ : ℝ) ^ (K n - k) * A k else 0) =
            (∑ n ∈ (Finset.range N).filter (fun n => k ∈ Finset.Icc (4 * n) (K n)),
              (2⁻¹ : ℝ) ^ (K n - k)) * A k := by
          rw [Finset.sum_mul, ← Finset.sum_filter]
        rw [hfac]
        refine mul_le_mul_of_nonneg_right ?_ (hA_nn k)
        let S_k : Finset ℕ := (Finset.range N).filter (fun n => k ∈ Finset.Icc (4 * n) (K n))
        let img : Finset ℕ := S_k.image (fun n => K n - k)
        have hinj_Sk : Set.InjOn (fun n => K n - k) (S_k : Set ℕ) := by
          intro a ha b hb hab
          have hka : k ≤ K a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).2).2
          have hkb : k ≤ K b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).2).2
          have hab' : K a - k = K b - k := hab
          exact hK_strict.injective (by omega)
        have hsum_img : ∑ n ∈ S_k, (2⁻¹ : ℝ) ^ (K n - k) = ∑ m ∈ img, (2⁻¹ : ℝ) ^ m :=
          (Finset.sum_image (fun a ha b hb h => hinj_Sk ha hb h)).symm
        rw [hsum_img]
        have hgeom : Summable (fun m : ℕ => (2⁻¹ : ℝ) ^ m) :=
          summable_geometric_of_lt_one (by positivity) (by norm_num)
        have hle_tsum : ∑ m ∈ img, (2⁻¹ : ℝ) ^ m ≤ ∑' m : ℕ, (2⁻¹ : ℝ) ^ m :=
          Summable.sum_le_tsum img (fun _ _ => by positivity) hgeom
        have htsum_eq : ∑' m : ℕ, (2⁻¹ : ℝ) ^ m = 2 := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
        linarith
      have hA_bd := hA_sum_bound M
      have hstep3 : (9 / 8 : ℝ) * (2 * ∑ k ∈ Finset.range M, A k) ≤ C_rhs := by
        dsimp only [C_rhs]; linarith
      nlinarith
    exact (le_div_iff₀ hC_lhs_pos).mpr (by linarith)
  -- Convert partial sum bound to ENNReal tsum bound and apply Tonelli (lintegral_tsum)
  have htsum_lt_top :
      (∑' n : ℕ, ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹) * volume (U_of n)) < ⊤ := by
    have hle : (∑' n : ℕ, ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹) * volume (U_of n)) ≤
        ENNReal.ofReal (C_rhs / C_lhs) := by
      refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
      have hterm : ∀ n : ℕ,
          ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹) * volume (U_of n) =
          ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹ * volume.real (U_of n)) := fun n => by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (shellBudgetEnvelope_pos hB1 n).le),
          measureReal_def, ENNReal.ofReal_toReal (hU_fin n)]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.range N)
        (f := fun x => (shellBudgetEnvelope B x)⁻¹ * volume.real (U_of x))
        (fun x _ => mul_nonneg (inv_nonneg.mpr (shellBudgetEnvelope_pos hB1 x).le)
          (by unfold Measure.real; exact ENNReal.toReal_nonneg))]
      exact ENNReal.ofReal_le_ofReal (hpartial N)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  let f : ℕ → ℂ → ℝ≥0∞ := fun n =>
    (U_of n).indicator (fun _ => ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹))
  have hf_meas : ∀ n, Measurable (f n) := fun n =>
    measurable_const.indicator (hU_meas n)
  have hint : (∫⁻ c, (∑' n : ℕ, f n c) ∂volume) < ⊤ := by
    rw [lintegral_tsum (fun n => (hf_meas n).aemeasurable)]
    have heq : ∀ n : ℕ, ∫⁻ c, f n c ∂volume =
        ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹) * volume (U_of n) := fun n => by
      dsimp only [f]
      rw [lintegral_indicator (hU_meas n), setLIntegral_const]
    simp_rw [heq]
    exact htsum_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hf_meas) hint.ne] with c hc
  refine ne_top_of_le_ne_top hc.ne (ENNReal.tsum_le_tsum fun n => ?_)
  by_cases hmem : c ∈ diskBudgetSliceAt B R N₀ j n
  · rw [Set.indicator_of_mem hmem]
    dsimp only [f]
    rw [Set.indicator_of_mem (hU_cover n hmem)]
  · rw [Set.indicator_of_notMem hmem]
    exact bot_le

/-- Original Theorem 1A (Cells 1 & 2 — Global A.E. Log-Free Disk-Window Budget Tonelli Summability):
For EVERY count profile `B : ℕ → ℕ` (`∀ n, 1 ≤ B n`) and almost every `c : ℂ`, for ALL `C₀ ≥ 1`,
`r₀ > 0`, `C₁ ≥ 1`, the indicator sum of `(shellBudgetEnvelope B n)⁻¹` over all 16-adic scales `n`
where `HasDiskWindowBudgetAt B C₀ r₀ C₁ c n` holds is finite (zero log factors, zero lower-annulus
distance constraint, arbitrary `c`-dependent scale sets). -/
public theorem ae_logFreeDiskWindowBudget_summable {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n) :
    ∀ᵐ c ∂volume, ∀ (C₀ r₀ : ℝ) (C₁ : ℕ), 1 ≤ C₀ → 0 < r₀ → 1 ≤ C₁ →
      (∑' n : ℕ, if HasDiskWindowBudgetAt B C₀ r₀ C₁ c n
        then ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹) else 0) ≠ ⊤ := by
  have hall : ∀ᵐ c ∂volume, ∀ (p : ℕ × ℕ × ℤ),
      (∑' n : ℕ, (diskBudgetSliceAt B p.1 p.2.1 p.2.2 n).indicator
        (fun _ => ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹)) c) ≠ ⊤ :=
    ae_all_iff.mpr fun ⟨R, N₀, j⟩ => ae_diskBudgetSlice_summable hB1 R N₀ j
  filter_upwards [hall] with c hc C₀ r₀ C₁ hC₀ hr₀ hC₁
  let R : ℕ := Nat.floor ‖c‖ + 1
  let N₀ : ℕ := max (Nat.ceil C₀) C₁
  let j : ℤ := ⌊Real.logb 16 r₀⌋
  have hnorm : ‖c‖ < (R : ℝ) := by
    dsimp only [R]; push_cast; exact Nat.lt_floor_add_one ‖c‖
  have hC₀_le : C₀ ≤ (N₀ + 1 : ℝ) := by
    have h1 : C₀ ≤ (Nat.ceil C₀ : ℝ) := Nat.le_ceil C₀
    have h2 : (Nat.ceil C₀ : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_max_left (Nat.ceil C₀) C₁
    linarith
  have hC₁_le : C₁ ≤ N₀ + 1 := Nat.le_succ_of_le (le_max_right _ _)
  have hr₀_ge : (16 : ℝ) ^ j ≤ r₀ := by
    calc (16 : ℝ) ^ j = (16 : ℝ) ^ (j : ℝ) := (Real.rpow_intCast 16 j).symm
      _ ≤ (16 : ℝ) ^ Real.logb 16 r₀ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
      _ = r₀ := Real.rpow_logb (by norm_num) (by norm_num) hr₀
  have hr₀_lt : r₀ < (16 : ℝ) ^ (j + 1) := by
    calc r₀ = (16 : ℝ) ^ Real.logb 16 r₀ := (Real.rpow_logb (by norm_num) (by norm_num) hr₀).symm
      _ < (16 : ℝ) ^ ((j : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.lt_floor_add_one _)
      _ = (16 : ℝ) ^ (j + 1) := by
          rw [← Real.rpow_intCast 16 (j + 1), Int.cast_add, Int.cast_one]
  refine ne_top_of_le_ne_top (hc (R, N₀, j)) (ENNReal.tsum_le_tsum fun n => ?_)
  by_cases h : HasDiskWindowBudgetAt B C₀ r₀ C₁ c n
  · have hmem : c ∈ diskBudgetSliceAt B R N₀ j n :=
      ⟨hnorm, C₀, r₀, C₁, hC₀, hC₀_le, hr₀_ge, hr₀_lt, hC₁, hC₁_le, h⟩
    simp only [h, ↓reduceIte, Set.indicator_of_mem hmem, le_rfl]
  · simp only [h, ↓reduceIte, zero_le]

/-- Subsequence-sparse disk-window crowding along an arbitrary `c`-dependent set of scales `S : Set ℕ`. -/
@[expose] public def LogFreeSubseqDiskWindowCrowd (B : ℕ → ℕ) (c : ℂ) : Prop :=
  ∃ (C₀ r₀ : ℝ) (C₁ : ℕ) (S : Set ℕ),
    1 ≤ C₀ ∧ 0 < r₀ ∧ 1 ≤ C₁ ∧
    (∀ n ∈ S, HasDiskWindowBudgetAt B C₀ r₀ C₁ c n) ∧
    ¬Summable (fun n : ℕ => if n ∈ S then (shellBudgetEnvelope B n)⁻¹ else 0)

/-- Original Theorem 1B (Cells 1 & 2 — Unconditional Subsequence-Sparse Disk-Window Zero-Area Theorem). -/
public theorem volume_logFreeSubseqDiskWindowCrowd_eq_zero {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n) :
    volume {c : ℂ | LogFreeSubseqDiskWindowCrowd B c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_logFreeDiskWindowBudget_summable hB1] with c hglob
  rintro ⟨C₀, r₀, C₁, S, hC₀, hr₀, hC₁, hS, hnot⟩
  let g : ℕ → ℝ := fun n => if n ∈ S then (shellBudgetEnvelope B n)⁻¹ else 0
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n => by
    dsimp only [g]
    split_ifs
    · exact inv_nonneg.mpr (shellBudgetEnvelope_pos hB1 n).le
    · exact le_rfl
  have htop : (∑' n : ℕ, ENNReal.ofReal (g n)) = ⊤ := by
    by_contra hne
    apply hnot
    refine summable_of_sum_le hg_nn (c := (∑' n : ℕ, ENNReal.ofReal (g n)).toReal) fun F => ?_
    have hle_enn : ENNReal.ofReal (∑ n ∈ F, g n) ≤ ∑' n : ℕ, ENNReal.ofReal (g n) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => hg_nn n)]
      exact ENNReal.sum_le_tsum F
    have htr := ENNReal.toReal_mono hne hle_enn
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ => hg_nn n)] at htr
  have hle : (∑' n : ℕ, ENNReal.ofReal (g n)) ≤
      ∑' n : ℕ, if HasDiskWindowBudgetAt B C₀ r₀ C₁ c n
        then ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹) else 0 := by
    refine ENNReal.tsum_le_tsum fun n => ?_
    by_cases hn : n ∈ S
    · have hdb := hS n hn
      simp only [g, hn, hdb, ↓reduceIte, le_rfl]
    · simp only [g, hn, ↓reduceIte, ENNReal.ofReal_zero, zero_le]
  rw [htop] at hle
  exact hglob C₀ r₀ C₁ hC₀ hr₀ hC₁ (top_unique hle)

/-! ### Section 2: Cell 3 — `c`-Dependent Subsequence-Sparse & Subset-Filtered Shell-Budget Elimination -/

/-- Single-scale log-free shell-budget crowding predicate at 16-adic scale `r_n = r₀ * 16⁻ⁿ`. -/
@[expose] public def HasShellBudgetAt (B : ℕ → ℕ) (C₀ r₀ : ℝ) (C₁ : ℕ) (c : ℂ) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (V : Fin (m + 1) → ↑components),
    let rn : ℝ := r₀ * ((16 : ℝ)⁻¹) ^ n
    1 ≤ m ∧ m ≤ C₁ * B n ∧
    Function.Injective (fun i : Fin m => V i.castSucc) ∧
    (∀ i : Fin m,
      ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc))) ⊆
        attracting ∩ {z : ℂ | rn / 4 < dist c z ∧ dist c z < 3 * rn}) ∧
    1 / (4 * C₀) ≤ ∑ i : Fin m, (Real.sqrt (score c (V i.castSucc)))⁻¹

/-- Bridge: `HasShellBudgetAt B C₀ r₀ C₁ c n` implies `HasDiskWindowBudgetAt B (4 * C₀) r₀ C₁ c n`. -/
public lemma hasShellBudgetAt_imp_hasDiskWindowBudgetAt {B : ℕ → ℕ} {C₀ r₀ : ℝ} {C₁ : ℕ}
    {c : ℂ} {n : ℕ} (_hC₀ : 1 ≤ C₀) (hr₀ : 0 < r₀) (h : HasShellBudgetAt B C₀ r₀ C₁ c n) :
    HasDiskWindowBudgetAt B (4 * C₀) r₀ C₁ c n := by
  obtain ⟨m, V, hm1, hmB, hinj, hball, hlower⟩ := h
  set rn : ℝ := r₀ * ((16 : ℝ)⁻¹) ^ n
  have hrn_pos : 0 < rn := by positivity
  refine ⟨m, fun i => V i.castSucc, hm1, hmB, hinj, ?_, ?_⟩
  · intro i
    set U := V i.castSucc
    have hjac := jac_pos U
    have hmem_center : (central U).val ∈ ball (central U).val (1 / (4 * jac U)) :=
      Metric.mem_ball_self (by positivity)
    have hcenter : rn / 4 < dist c (central U).val ∧ dist c (central U).val < 3 * rn :=
      (hball i hmem_center).2
    refine ⟨by change dist c (central U).val < 4 * rn; linarith [hcenter.2], ?_⟩
    have hrad_le : 1 / (4 * jac U) ≤ 6 * rn := by
      by_contra hgt
      push Not at hgt
      let z : ℂ := (central U).val + ((6 * rn : ℝ) : ℂ)
      have hz_ball : z ∈ ball (central U).val (1 / (4 * jac U)) := by
        rw [Metric.mem_ball, Complex.dist_eq]
        dsimp only [z]
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact hgt
      have hz_dist : dist c z < 3 * rn := (hball i hz_ball).2.2
      have htri : dist (central U).val z ≤ dist (central U).val c + dist c z := dist_triangle _ _ _
      have hdz : dist (central U).val z = 6 * rn := by
        rw [Complex.dist_eq]; dsimp only [z]
        rw [sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [dist_comm (central U).val c] at htri
      linarith [hcenter.2, hz_dist, htri, hdz]
    have heq : (jac U)⁻¹ = 4 * (1 / (4 * jac U)) := by field_simp [hjac.ne']
    change (jac U)⁻¹ ≤ 24 * rn
    linarith
  · have hterm : ∀ i : Fin m,
        (Real.sqrt (score c (V i.castSucc)))⁻¹ ≤ 4 * (rn * jac (V i.castSucc))⁻¹ := by
      intro i
      set U := V i.castSucc
      have hjac := jac_pos U
      have hmem_center : (central U).val ∈ ball (central U).val (1 / (4 * jac U)) :=
        Metric.mem_ball_self (by positivity)
      have hd_gt : rn / 4 < dist c (central U).val := (hball i hmem_center).2.1
      have hd_pos : 0 < dist c (central U).val := by linarith
      have hsq : Real.sqrt (score c U) = dist c (central U).val * jac U := by
        unfold score; exact Real.sqrt_sq (by positivity)
      rw [hsq, mul_inv, mul_inv]
      have hd_inv : (dist c (central U).val)⁻¹ ≤ 4 * rn⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hd_pos hrn_pos]
        linarith
      nlinarith [inv_pos.mpr hjac]
    have hsum : 1 / (4 * C₀) ≤ 4 * ∑ i : Fin m, (rn * jac (V i.castSucc))⁻¹ := by
      calc 1 / (4 * C₀)
          ≤ ∑ i : Fin m, (Real.sqrt (score c (V i.castSucc)))⁻¹ := hlower
        _ ≤ ∑ i : Fin m, 4 * (rn * jac (V i.castSucc))⁻¹ := Finset.sum_le_sum fun i _ => hterm i
        _ = 4 * ∑ i : Fin m, (rn * jac (V i.castSucc))⁻¹ := (Finset.mul_sum _ _ _).symm
    change 1 / (4 * (4 * C₀)) ≤ ∑ i : Fin m, (rn * jac (V i.castSucc))⁻¹
    have heq : 1 / (4 * (4 * C₀)) = (1 / (4 * C₀)) / 4 := by ring
    linarith

/-- Original Theorem 2A (Cell 3 — Global A.E. Log-Free Shell-Budget Tonelli Summability):
For EVERY count profile `B : ℕ → ℕ` (`∀ n, 1 ≤ B n`) and almost every `c : ℂ`, for ALL `C₀ ≥ 1`,
`r₀ > 0`, `C₁ ≥ 1`,
  `∑' n : ℕ, (if HasShellBudgetAt B C₀ r₀ C₁ c n then ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹) else 0) ≠ ⊤`. -/
public theorem ae_logFreeShellBudget_summable {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n) :
    ∀ᵐ c ∂volume, ∀ (C₀ r₀ : ℝ) (C₁ : ℕ), 1 ≤ C₀ → 0 < r₀ → 1 ≤ C₁ →
      (∑' n : ℕ, if HasShellBudgetAt B C₀ r₀ C₁ c n
        then ENNReal.ofReal ((shellBudgetEnvelope B n)⁻¹) else 0) ≠ ⊤ := by
  filter_upwards [ae_logFreeDiskWindowBudget_summable hB1] with c hglob C₀ r₀ C₁ hC₀ hr₀ hC₁
  refine ne_top_of_le_ne_top (hglob (4 * C₀) r₀ C₁ (by linarith) hr₀ hC₁) (ENNReal.tsum_le_tsum fun n => ?_)
  by_cases h : HasShellBudgetAt B C₀ r₀ C₁ c n
  · have hdb := hasShellBudgetAt_imp_hasDiskWindowBudgetAt hC₀ hr₀ h
    simp only [h, hdb, ↓reduceIte, le_rfl]
  · simp only [h, ↓reduceIte, zero_le]

/-- Cell 3 `c`-dependent subsequence-sparse shell-budget crowding: strictly generalizes Pass 186's
`LogFreeShellBudgetCrowd B c` from `∀ n` to an arbitrary `c`-dependent scale set `S : Set ℕ` with
`¬Summable (fun n => if n ∈ S then (shellBudgetEnvelope B n)⁻¹ else 0)`. -/
@[expose] public def LogFreeSubseqShellBudgetCrowd (B : ℕ → ℕ) (c : ℂ) : Prop :=
  ∃ (C₀ r₀ : ℝ) (C₁ : ℕ) (S : Set ℕ),
    1 ≤ C₀ ∧ 0 < r₀ ∧ 1 ≤ C₁ ∧
    (∀ n ∈ S, HasShellBudgetAt B C₀ r₀ C₁ c n) ∧
    ¬Summable (fun n : ℕ => if n ∈ S then (shellBudgetEnvelope B n)⁻¹ else 0)

/-- Original Theorem 2B (Cell 3 — Unconditional `c`-Dependent Subsequence-Sparse Shell-Budget
Zero-Area Theorem). -/
public theorem volume_logFreeSubseqShellBudgetCrowd_eq_zero {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n) :
    volume {c : ℂ | LogFreeSubseqShellBudgetCrowd B c} = 0 := by
  refine measure_mono_null ?_ (volume_logFreeSubseqDiskWindowCrowd_eq_zero hB1)
  rintro c ⟨C₀, r₀, C₁, S, hC₀, hr₀, hC₁, hS, hnot⟩
  exact ⟨4 * C₀, r₀, C₁, S, by linarith, hr₀, hC₁,
    fun n hn => hasShellBudgetAt_imp_hasDiskWindowBudgetAt hC₀ hr₀ (hS n hn), hnot⟩

/-- Subset-filtered `c`-dependent subsequence-sparse shell-budget crowding in Cell 3:
even when the full shell count `m n` grows arbitrarily fast (e.g. super-exponentially), if on a
`c`-dependent scale set `S` with diverging `∑_{n ∈ S} (shellBudgetEnvelope B n)⁻¹` there exists
a subset `F n : Finset (Fin (m n))` of size `1 ≤ (F n).card ≤ C₁ * B n` carrying radial-width
sum `≥ 1 / (4 * C₀)`, this predicate holds. -/
@[expose] public def SubsetLogFreeSubseqShellBudgetCrowd (B : ℕ → ℕ) (c : ℂ) : Prop :=
  ∃ (C₀ r₀ : ℝ) (C₁ : ℕ) (S : Set ℕ),
    1 ≤ C₀ ∧ 0 < r₀ ∧ 1 ≤ C₁ ∧
    ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components) (F : ∀ n : ℕ, Finset (Fin (m n))),
      let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
      (∀ n ∈ S, 1 ≤ (F n).card ∧ (F n).card ≤ C₁ * B n) ∧
      (∀ n ∈ S, Set.InjOn (fun i : Fin (m n) => V n i.castSucc) (F n : Set (Fin (m n)))) ∧
      (∀ n ∈ S, ∀ i ∈ F n,
        ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
          attracting ∩ {z : ℂ | r n / 4 < dist c z ∧ dist c z < 3 * r n}) ∧
      (∀ n ∈ S, 1 / (4 * C₀) ≤ ∑ i ∈ F n, (Real.sqrt (score c (V n i.castSucc)))⁻¹) ∧
      ¬Summable (fun n : ℕ => if n ∈ S then (shellBudgetEnvelope B n)⁻¹ else 0)

/-- Original Theorem 2C (Cell 3 — Unconditional Subset-Filtered Subsequence-Sparse Shell-Budget
Zero-Area Theorem). -/
public theorem volume_subsetLogFreeSubseqShellBudgetCrowd_eq_zero {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n) :
    volume {c : ℂ | SubsetLogFreeSubseqShellBudgetCrowd B c} = 0 := by
  refine measure_mono_null ?_ (volume_logFreeSubseqShellBudgetCrowd_eq_zero hB1)
  rintro c ⟨C₀, r₀, C₁, S, hC₀, hr₀, hC₁, m, V, F, hcard, hinj, hball, hlower, hnot⟩
  refine ⟨C₀, r₀, C₁, S, hC₀, hr₀, hC₁, fun n hn => ?_, hnot⟩
  let k : ℕ := (F n).card
  have hk1 : 1 ≤ k := (hcard n hn).1
  have hkB : k ≤ C₁ * B n := (hcard n hn).2
  let e : Fin k ≃ ↑(F n) := (Fintype.equivFinOfCardEq (Fintype.card_coe (F n))).symm
  let W : Fin (k + 1) → ↑components := fun j =>
    if h : j.val < k then V n (e ⟨j.val, h⟩).val.castSucc else V n (e ⟨0, hk1⟩).val.castSucc
  refine ⟨k, W, hk1, hkB, ?_, ?_, ?_⟩
  · intro a b hab
    have ha : a.castSucc.val < k := a.isLt
    have hb : b.castSucc.val < k := b.isLt
    simp only [W, ha, hb, ↓reduceDIte] at hab
    have hmem_a : (e ⟨a.castSucc.val, ha⟩).val ∈ (F n : Set (Fin (m n))) := (e ⟨a.castSucc.val, ha⟩).property
    have hmem_b : (e ⟨b.castSucc.val, hb⟩).val ∈ (F n : Set (Fin (m n))) := (e ⟨b.castSucc.val, hb⟩).property
    have heq_val : (e ⟨a.castSucc.val, ha⟩).val = (e ⟨b.castSucc.val, hb⟩).val :=
      hinj n hn hmem_a hmem_b hab
    have heq_sub : e ⟨a.castSucc.val, ha⟩ = e ⟨b.castSucc.val, hb⟩ := Subtype.ext heq_val
    have heq_fin : (⟨a.castSucc.val, ha⟩ : Fin k) = ⟨b.castSucc.val, hb⟩ := e.injective heq_sub
    exact Fin.ext (congrArg Fin.val heq_fin)
  · intro i
    have hi : i.castSucc.val < k := i.isLt
    simp only [W, hi, ↓reduceDIte]
    exact hball n hn (e ⟨i.castSucc.val, hi⟩).val (e ⟨i.castSucc.val, hi⟩).property
  · have hsum_eq : ∑ i : Fin k, (Real.sqrt (score c (W i.castSucc)))⁻¹ =
        ∑ j ∈ F n, (Real.sqrt (score c (V n j.castSucc)))⁻¹ := by
      have h1 : ∑ i : Fin k, (Real.sqrt (score c (W i.castSucc)))⁻¹ =
          ∑ i : Fin k, (Real.sqrt (score c (V n (e i).val.castSucc)))⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.castSucc.val < k := i.isLt
        simp only [W, hi, ↓reduceDIte]
        rfl
      rw [h1, Equiv.sum_comp e (fun x : ↑(F n) => (Real.sqrt (score c (V n x.val.castSucc)))⁻¹)]
      exact Finset.sum_coe_sort (F n) (fun j => (Real.sqrt (score c (V n j.castSucc)))⁻¹)
    rw [hsum_eq]
    exact hlower n hn

/-- Original Corollary 2D (Cell 3 — `liminf` Bounded-Count Elimination along Any `c`-Dependent
Infinite Subsequence of Scales, with NO `ZeroAttractingDensity` and NO score upper bound). -/
public theorem volume_liminfBoundedShellCrowd_eq_zero :
    volume {c : ℂ | ∃ (C₀ r₀ : ℝ) (C₁ : ℕ), 1 ≤ C₀ ∧ 0 < r₀ ∧ 1 ≤ C₁ ∧
      ∃ᶠ n in atTop, HasShellBudgetAt (fun _ => 1) C₀ r₀ C₁ c n} = 0 := by
  refine measure_mono_null ?_ (volume_logFreeSubseqShellBudgetCrowd_eq_zero (B := fun _ => 1) (fun _ => le_rfl))
  rintro c ⟨C₀, r₀, C₁, hC₀, hr₀, hC₁, hfreq⟩
  let S : Set ℕ := {n : ℕ | HasShellBudgetAt (fun _ => 1) C₀ r₀ C₁ c n}
  refine ⟨C₀, r₀, C₁, S, hC₀, hr₀, hC₁, fun n hn => hn, ?_⟩
  intro hsumm
  have h0 : Tendsto (fun n : ℕ => if n ∈ S then (shellBudgetEnvelope (fun _ => 1) n)⁻¹ else 0) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have hlt : ∀ᶠ n in atTop, (if n ∈ S then (shellBudgetEnvelope (fun _ => 1) n)⁻¹ else 0) < (1 : ℝ) :=
    h0.eventually (gt_mem_nhds one_pos)
  obtain ⟨n, hnS, hnlt⟩ := (hfreq.and_eventually hlt).exists
  have henv : shellBudgetEnvelope (fun _ => 1) n = 1 := by
    simpa using shellBudgetEnvelope_eq_of_mono (B := fun _ => 1) (fun _ => le_rfl) n
  have hmem : n ∈ S := hnS
  simp only [hmem, ↓reduceIte, henv, inv_one] at hnlt
  exact lt_irrefl (1 : ℝ) hnlt

/-- Original Corollary 2E (Cell 3 — Subsequence-Sparse Linear Shell-Count Elimination):
eliminates every `c` whose shell counts satisfy `m n ≤ C₁ * (n + 1)` (or contain a heavy subset of size
`≤ C₁ * (n + 1)`) along any `c`-dependent scale set `S` with `¬Summable (fun n => if n ∈ S then ((n + 1 : ℝ))⁻¹ else 0)`. -/
public theorem volume_subseqLinearShellCrowd_eq_zero :
    volume {c : ℂ | ∃ (C₀ r₀ : ℝ) (C₁ : ℕ) (S : Set ℕ), 1 ≤ C₀ ∧ 0 < r₀ ∧ 1 ≤ C₁ ∧
      (∀ n ∈ S, HasShellBudgetAt (fun n => n + 1) C₀ r₀ C₁ c n) ∧
      ¬Summable (fun n : ℕ => if n ∈ S then ((n + 1 : ℝ))⁻¹ else 0)} = 0 := by
  refine measure_mono_null ?_
    (volume_logFreeSubseqShellBudgetCrowd_eq_zero (B := fun n => n + 1) (fun n => Nat.succ_pos n))
  rintro c ⟨C₀, r₀, C₁, S, hC₀, hr₀, hC₁, hS, hnot⟩
  refine ⟨C₀, r₀, C₁, S, hC₀, hr₀, hC₁, hS, ?_⟩
  have heq : (fun n : ℕ => if n ∈ S then (shellBudgetEnvelope (fun k => k + 1) n)⁻¹ else 0) =
      (fun n : ℕ => if n ∈ S then ((n + 1 : ℝ))⁻¹ else 0) := by
    ext n
    have henv : shellBudgetEnvelope (fun k => k + 1) n = (n + 1 : ℝ) := by
      simpa using shellBudgetEnvelope_eq_of_mono (B := fun k => k + 1) (fun k => Nat.le_succ _) n
    rw [henv]
  rwa [heq]

/-! ### Section 3: Cell 4 (`Periods.hidden ∩ HasFixedScalePeer`) Bridge &
Updated 5-Fold Open-Cell Reduction -/

/-- Original Theorem 3A (Cell 4 Structural Inclusion):
Every `c ∈ Periods.hidden` with `HasFixedScalePeer c` unconditionally satisfies `MicroscopicWindowPeer c`
(complementing Pass 186's `macroscopicWindowPeer_not_mem_hidden` and `multiScaleShellCrowd_not_mem_hidden`). -/
public theorem hidden_hasFixedScalePeer_imp_microscopicWindowPeer
    {c : ℂ} (hh : c ∈ Periods.hidden) (hpeer : HasFixedScalePeer c) :
    MicroscopicWindowPeer c := by
  obtain ⟨U, D, r, hwin, hrjac, hjac, hper, hr0, _, _, _, hD⟩ :=
    hasFixedScalePeer_perturb_limit_and_period_atTop hpeer
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hdist_ge : ∀ W : ↑components, Metric.infDist c Mᶜ ≤ dist c (central W).val := hmax.2.2.2
  have h4r : ∀ᶠ k in atTop, 4 * r k ≤ dist c (central (U k)).val := by
    filter_upwards [hr0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Metric.infDist c Mᶜ / 4))] with k hk
    linarith [hdist_ge (U k)]
  exact ⟨U, D, r, hwin, hrjac, hjac, hper, hr0, h4r, hD⟩

/-- Global a.e. Tonelli dyadic-grid shell-budget summability bundle for bounded (`B = 1`) and
linear (`B n = n + 1`) count profiles. -/
@[expose] public def GlobalTonelliGridShellSummable (c : ℂ) : Prop :=
  (∀ (C₀ r₀ : ℝ) (C₁ : ℕ), 1 ≤ C₀ → 0 < r₀ → 1 ≤ C₁ →
    (∑' n : ℕ, if HasShellBudgetAt (fun _ => 1) C₀ r₀ C₁ c n
      then ENNReal.ofReal ((shellBudgetEnvelope (fun _ => 1) n)⁻¹) else 0) ≠ ⊤) ∧
  (∀ (C₀ r₀ : ℝ) (C₁ : ℕ), 1 ≤ C₀ → 0 < r₀ → 1 ≤ C₁ →
    (∑' n : ℕ, if HasShellBudgetAt (fun k => k + 1) C₀ r₀ C₁ c n
      then ENNReal.ofReal ((shellBudgetEnvelope (fun k => k + 1) n)⁻¹) else 0) ≠ ⊤)

public theorem ae_global_tonelliGridShellSummable :
    ∀ᵐ c ∂volume, GlobalTonelliGridShellSummable c := by
  filter_upwards [ae_logFreeShellBudget_summable (B := fun _ => 1) (fun _ => le_rfl),
    ae_logFreeShellBudget_summable (B := fun k => k + 1) (fun k => Nat.succ_pos k)] with c h1 h2
  exact ⟨h1, h2⟩

public theorem volume_not_globalTonelliGridShellSummable :
    volume {c : ℂ | ¬GlobalTonelliGridShellSummable c} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  exact ae_global_tonelliGridShellSummable.mono fun _ hc hnot => hnot hc

/-- Original Corollary 2F (Cell 3 — Subsequence-Sparse `O(n log n)` Shell-Count Elimination):
eliminates every `c` whose shell counts satisfy `m n ≤ C₁ * (n + 1) * (Nat.log 2 (n + 2) + 1)`
(or contain a heavy subset of that size) along any `c`-dependent scale set `S` with
`¬Summable (fun n => if n ∈ S then (((n + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ)⁻¹ else 0)`. -/
public theorem volume_subseqLogLinearShellCrowd_eq_zero :
    volume {c : ℂ | ∃ (C₀ r₀ : ℝ) (C₁ : ℕ) (S : Set ℕ), 1 ≤ C₀ ∧ 0 < r₀ ∧ 1 ≤ C₁ ∧
      (∀ n ∈ S, HasShellBudgetAt (fun k => (k + 1) * (Nat.log 2 (k + 2) + 1)) C₀ r₀ C₁ c n) ∧
      ¬Summable (fun n : ℕ =>
        if n ∈ S then ((((n + 1) * (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ))⁻¹ else 0)} = 0 := by
  let B : ℕ → ℕ := fun k => (k + 1) * (Nat.log 2 (k + 2) + 1)
  have hB1 : ∀ n, 1 ≤ B n := fun n => Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos _)
  have hmono : ∀ n, B n ≤ B (n + 1) := fun n =>
    Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ _)))
  refine measure_mono_null ?_ (volume_logFreeSubseqShellBudgetCrowd_eq_zero hB1)
  rintro c ⟨C₀, r₀, C₁, S, hC₀, hr₀, hC₁, hS, hnot⟩
  refine ⟨C₀, r₀, C₁, S, hC₀, hr₀, hC₁, hS, ?_⟩
  have heq : (fun n : ℕ => if n ∈ S then (shellBudgetEnvelope B n)⁻¹ else 0) =
      (fun n : ℕ => if n ∈ S then ((B n : ℝ))⁻¹ else 0) := by
    ext n
    rw [shellBudgetEnvelope_eq_of_mono hmono n]
  rwa [heq]

/-- Original Theorem 3B (Null-Equivalence Upgrade for All 5 Open Cells):
Intersecting any measurable or non-measurable set `S : Set ℂ` (in particular Cell 3 of
`volume_infiniteReturns_eq_zero_iff_fivefold_exterior_ratio_cells`) with
`GlobalTonelliGridShellSummable` preserves `volume = 0`. -/
public theorem volume_inter_globalTonelliGridShellSummable_eq_zero_iff (S : Set ℂ) :
    volume S = 0 ↔ volume (S ∩ {c : ℂ | GlobalTonelliGridShellSummable c}) = 0 := by
  constructor
  · intro hS; exact measure_mono_null Set.inter_subset_left hS
  · intro hI
    refine measure_mono_null
      (t := (S ∩ {c : ℂ | GlobalTonelliGridShellSummable c}) ∪
        {c : ℂ | ¬GlobalTonelliGridShellSummable c})
      (fun c hc => by
        by_cases hg : GlobalTonelliGridShellSummable c
        · exact Or.inl ⟨hc, hg⟩
        · exact Or.inr hg)
      (measure_union_null hI volume_not_globalTonelliGridShellSummable)

end MandelbrotArea.QuadTransferKoebeTonelliGridSubseqBridge
