module

public import MandelbrotArea.QuadTransferKoebeExteriorRatioPureCountCellBridge
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pass 186: Log-Free Dyadic-Grid Shell-Budget Zero-Area Theorem (Cell 3) &
Hidden-Component / Macroscopic-Window Structural Bridges (Cells 1 & 4)

1. Section 1 (Cell 3 — Log-Free Dyadic-Grid Shell-Budget Zero-Area Theorem):
   Defines `LogFreeShellBudgetCrowd B c` (multi-scale 16-adic shell crowding with deterministic
   count profile `B : ℕ → ℕ` and `c`-dependent constants `C₀, r₀, C₁`, arbitrary unbounded scores)
   and the 8-adic smoothed envelope `shellBudgetEnvelope B n = max_{i ≤ n} (8^{i - n} * B i)`.
   Proves `volume_logFreeShellBudgetCrowd_eq_zero`:
     whenever `¬Summable (fun n => (shellBudgetEnvelope B n)⁻¹)`,
     `volume {c : ℂ | LogFreeShellBudgetCrowd B c} = 0`.
   Completely log-free and score-free, with zero cross-shell disjointness and zero Vitali/translated
   grid machinery (direct 16-adic grid covering + dyadic radius-scale binning + strict monotonicity
   of the cutoff level `K_n = 4n + ⌈log₂(γ · env(n))⌉` + `∑' U, (jac U)⁻² ≤ volume.real attracting / π`).
   Corollaries:
   - `volume_logFreeMonotoneShellCrowd_eq_zero` (any non-decreasing `B` with `∑ (B n)⁻¹ = ∞`,
     covering `O(n)`, `O(n log n)`, `O(n log n log log n)`, etc.)
   - `volume_linearShellCrowd_eq_zero` (`B n = n + 1`, eliminating linear shell count growth, which
     Pass 185's iterated-log theorem could not reach).

2. Section 2 (Cells 1, 3, 4 Structural Bridges):
   - `macroscopicWindowPeer_not_mem_hidden` and `multiScaleShellCrowd_not_mem_hidden`:
     neither Cell 1 nor Cell 3 can intersect `Periods.hidden`.
   - `hidden_hasFixedScalePeer_injective_subseq_jac_and_satellite_summable`:
     on every `c ∈ Periods.hidden` with `HasFixedScalePeer c`, extracts an injective subsequence of
     `(U, D)` with pointwise log-free summability of both `((jac (U (φ j)))^2)⁻¹` and
     `((jac (D (φ j)))^2)⁻¹`.
-/

namespace MandelbrotArea.QuadTransferKoebeLogFreeShellBudgetBridge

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
open MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge
open MandelbrotArea.QuadTransferKoebeWindowDeficitHolderCollarBridge
open MandelbrotArea.QuadTransferKoebeExteriorRatioPureCountCellBridge

/-! ### Helper lemmas for global `(jac U)⁻²` summability -/

private lemma volume_attracting_lt_top''' : volume attracting < ⊤ :=
  lt_of_le_of_lt (measure_mono all_subset) Interior.finite_M.lt_top

private lemma summable_inv_jac_sq : Summable (fun U : ↑components => ((jac U) ^ 2)⁻¹) := by
  refine summable_of_sum_le (fun U => by positivity) (c := volume.real attracting / Real.pi) ?_
  intro F
  have hterm : ∀ U : ↑components, ((jac U) ^ 2)⁻¹ ≤ volume.real U.val / Real.pi := by
    intro U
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
    have hfin : volume attracting ≠ ⊤ := volume_attracting_lt_top'''.ne
    have hfin_each : ∀ U ∈ F, volume U.val ≠ ⊤ := fun U _ =>
      measure_ne_top_of_subset (component_sub U) Interior.finite_M
    have htoReal := ENNReal.toReal_mono hfin hle_enn
    rwa [ENNReal.toReal_sum hfin_each] at htoReal
  exact hsum_le.trans (div_le_div_of_nonneg_right hvol_le Real.pi_pos.le)


/-! ### Section 1: Cell 3 — Log-Free Dyadic-Grid Shell-Budget Zero-Area Theorem -/

/-- The 8-adic smoothed count envelope `shellBudgetEnvelope B n = max_{i ≤ n} (8^{i - n} * B i)`.
It satisfies `B n ≤ shellBudgetEnvelope B n` and `shellBudgetEnvelope B n / 8 ≤ shellBudgetEnvelope B (n + 1)`,
ensuring strict monotonicity of the dyadic cutoff level even for arbitrary non-monotone `B`. -/
@[expose] public noncomputable def shellBudgetEnvelope (B : ℕ → ℕ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    fun i => (B i : ℝ) / (8 : ℝ) ^ (n - i)

public theorem shellBudgetEnvelope_ge_self (B : ℕ → ℕ) (n : ℕ) :
    (B n : ℝ) ≤ shellBudgetEnvelope B n := by
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  unfold shellBudgetEnvelope
  have hle := Finset.le_sup' (f := fun i => (B i : ℝ) / (8 : ℝ) ^ (n - i)) hmem
  simpa using hle

public theorem shellBudgetEnvelope_pos {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n) (n : ℕ) :
    0 < shellBudgetEnvelope B n := by
  have h1 : (1 : ℝ) ≤ (B n : ℝ) := by exact_mod_cast hB1 n
  linarith [shellBudgetEnvelope_ge_self B n]

public theorem shellBudgetEnvelope_div_eight_le_succ (B : ℕ → ℕ) (n : ℕ) :
    shellBudgetEnvelope B n / 8 ≤ shellBudgetEnvelope B (n + 1) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  unfold shellBudgetEnvelope
  refine Finset.sup'_le _ _ fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi' : i ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  have hle := Finset.le_sup' (f := fun j => (B j : ℝ) / (8 : ℝ) ^ (n + 1 - j)) hi'
  have hpow : (8 : ℝ) ^ (n + 1 - i) = (8 : ℝ) ^ (n - i) * 8 := by
    have : n + 1 - i = (n - i) + 1 := by omega
    rw [this, pow_succ]
  rw [hpow, ← div_div] at hle
  linarith [mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 8),
    div_mul_cancel₀ ((B i : ℝ) / (8 : ℝ) ^ (n - i)) (by norm_num : (8 : ℝ) ≠ 0)]

public theorem shellBudgetEnvelope_eq_of_mono {B : ℕ → ℕ} (hmono : ∀ n, B n ≤ B (n + 1)) (n : ℕ) :
    shellBudgetEnvelope B n = (B n : ℝ) := by
  apply le_antisymm _ (shellBudgetEnvelope_ge_self B n)
  unfold shellBudgetEnvelope
  refine Finset.sup'_le _ _ fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hB_le : (B i : ℝ) ≤ (B n : ℝ) := by
    have hm : Monotone B := monotone_nat_of_le_succ hmono
    exact_mod_cast hm hi_le
  have hpow_ge : (1 : ℝ) ≤ (8 : ℝ) ^ (n - i) := one_le_pow₀ (by norm_num)
  exact (div_le_self (by positivity) hpow_ge).trans hB_le

/-- Log-free shell-budget crowding in Cell 3 with deterministic growth profile `B : ℕ → ℕ`:
allows arbitrary `c`-dependent `C₀, r₀, C₁` and arbitrary unbounded/oscillating scores, requiring
only within-shell distinctness, Koebe ball inclusion in the 16-adic annuli, radial width floor
`1 / (4 * C₀)`, and count bound `m n ≤ C₁ * B n`. -/
@[expose] public def LogFreeShellBudgetCrowd (B : ℕ → ℕ) (c : ℂ) : Prop :=
  ∃ (C₀ r₀ : ℝ) (C₁ : ℕ), 1 ≤ C₀ ∧ 0 < r₀ ∧ 1 ≤ C₁ ∧
    ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
      let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
      (∀ n, 1 ≤ m n) ∧
      (∀ n, m n ≤ C₁ * B n) ∧
      (∀ n, Function.Injective (fun i : Fin (m n) => V n i.castSucc)) ∧
      (∀ n (i : Fin (m n)),
        ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
          attracting ∩ {z : ℂ | r n / 4 < dist c z ∧ dist c z < 3 * r n}) ∧
      (∀ n, 1 / (4 * C₀) ≤ ∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹)

/-- Dyadic grid square of side `s` indexed by `p : ℤ × ℤ`. -/
private def gridSq (s : ℝ) (p : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (p.1 : ℝ) * s ≤ z.re ∧ z.re < ((p.1 : ℝ) + 1) * s ∧
           (p.2 : ℝ) * s ≤ z.im ∧ z.im < ((p.2 : ℝ) + 1) * s}

private lemma mem_gridSq_floor {s : ℝ} (hs : 0 < s) (z : ℂ) :
    z ∈ gridSq s (⌊z.re / s⌋, ⌊z.im / s⌋) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hs).mp (Int.floor_le (z.re / s))
  · exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (z.re / s))
  · exact (le_div_iff₀ hs).mp (Int.floor_le (z.im / s))
  · exact (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (z.im / s))

private lemma volume_gridSq_le {s : ℝ} (hs : 0 < s) (p : ℤ × ℤ) :
    volume (gridSq s p) ≤ ENNReal.ofReal (Real.pi * s ^ 2) := by
  let w : ℂ := ⟨((p.1 : ℝ) + 1 / 2) * s, ((p.2 : ℝ) + 1 / 2) * s⟩
  have hsub : gridSq s p ⊆ ball w s := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq]
    have hre : |z.re - w.re| ≤ s / 2 := by
      rw [abs_le]
      dsimp only [w]
      constructor <;> linarith [hz.1, hz.2.1]
    have him : |z.im - w.im| ≤ s / 2 := by
      rw [abs_le]
      dsimp only [w]
      constructor <;> linarith [hz.2.2.1, hz.2.2.2]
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
  calc volume (gridSq s p)
      ≤ volume (ball w s) := measure_mono hsub
    _ = ENNReal.ofReal s ^ 2 * ↑NNReal.pi := Complex.volume_ball w s
    _ = ENNReal.ofReal (Real.pi * s ^ 2) := by
        rw [← ENNReal.ofReal_pow hs.le, mul_comm,
          show (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi from by
            rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl,
          ← ENNReal.ofReal_mul Real.pi_pos.le]

/-- Dyadic radius scale index of a component `U` relative to `768 * a₀`. -/
private noncomputable def dyadicLevel (a₀ : ℝ) (U : ↑components) : ℕ :=
  Nat.floor (Real.logb 2 (768 * a₀ * jac U))

private lemma dyadicLevel_bounds {a₀ : ℝ} (_ha₀ : 0 < a₀) {U : ↑components}
    (hU : (jac U)⁻¹ ≤ 768 * a₀) :
    768 * a₀ * (2⁻¹ : ℝ) ^ (dyadicLevel a₀ U + 1) < (jac U)⁻¹ ∧
    (jac U)⁻¹ ≤ 768 * a₀ * (2⁻¹ : ℝ) ^ (dyadicLevel a₀ U) := by
  have hjac := jac_pos U
  set x : ℝ := 768 * a₀ * jac U
  have hx1 : 1 ≤ x := by
    dsimp only [x]
    have h := mul_le_mul_of_nonneg_right hU hjac.le
    rwa [inv_mul_cancel₀ hjac.ne'] at h
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  set k : ℕ := dyadicLevel a₀ U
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
    have hmul : 768 * a₀ < (jac U)⁻¹ * (2 : ℝ) ^ (k + 1) := by
      have := mul_lt_mul_of_pos_right hx_lt (inv_pos.mpr hjac)
      dsimp only [x] at this
      rwa [mul_assoc, mul_inv_cancel₀ hjac.ne', mul_one, mul_comm ((2 : ℝ) ^ (k + 1))] at this
    linarith
  · rw [inv_pow, le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have := mul_le_mul_of_nonneg_right h2k_le (inv_pos.mpr hjac).le
    dsimp only [x] at this
    rwa [mul_assoc, mul_inv_cancel₀ hjac.ne', mul_one, mul_comm ((2 : ℝ) ^ k)] at this

/-- Fixed-parameter slice of `LogFreeShellBudgetCrowd B` with bounded norm `‖c‖ < R`,
constants `C₀ ≤ N₀ + 1`, `C₁ ≤ N₀ + 1`, and scale `16^j ≤ r₀ < 16^(j+1)`. -/
private def logFreeSlice (B : ℕ → ℕ) (R N₀ : ℕ) (j : ℤ) : Set ℂ :=
  {c : ℂ | ‖c‖ < (R : ℝ) ∧
    ∃ (C₀ r₀ : ℝ) (C₁ : ℕ),
      1 ≤ C₀ ∧ C₀ ≤ (N₀ + 1 : ℝ) ∧
      (16 : ℝ) ^ j ≤ r₀ ∧ r₀ < (16 : ℝ) ^ (j + 1) ∧
      1 ≤ C₁ ∧ C₁ ≤ N₀ + 1 ∧
      ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
        let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
        (∀ n, 1 ≤ m n) ∧
        (∀ n, m n ≤ C₁ * B n) ∧
        (∀ n, Function.Injective (fun i : Fin (m n) => V n i.castSucc)) ∧
        (∀ n (i : Fin (m n)),
          ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
            attracting ∩ {z : ℂ | r n / 4 < dist c z ∧ dist c z < 3 * r n}) ∧
        (∀ n, 1 / (4 * C₀) ≤ ∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹)}

private lemma volume_logFreeSlice_eq_zero {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n)
    (hdiv : ¬Summable (fun n : ℕ => (shellBudgetEnvelope B n)⁻¹))
    (R N₀ : ℕ) (j : ℤ) :
    volume (logFreeSlice B R N₀ j) = 0 := by
  set E : Set ℂ := logFreeSlice B R N₀ j
  have hE_sub : E ⊆ ball (0 : ℂ) (R : ℝ) := fun c hc => by
    rw [Metric.mem_ball, dist_zero_right]; exact hc.1
  have hE_fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono hE_sub)
  by_contra hne0
  have hvol_pos : 0 < volume.real E := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr hne0, lt_top_iff_ne_top.mpr hE_fin⟩
  set a₀ : ℝ := (16 : ℝ) ^ j
  have ha₀ : 0 < a₀ := zpow_pos (by norm_num) j
  set C₀m : ℝ := (N₀ + 1 : ℝ)
  have hC₀m : 1 ≤ C₀m := by dsimp only [C₀m]; linarith
  set C₁m : ℕ := N₀ + 1
  have hC₁m : 1 ≤ C₁m := Nat.succ_le_succ (Nat.zero_le N₀)
  set c_const : ℝ := 1 / (768 * C₀m)
  have hc_pos : 0 < c_const := by positivity
  set γ : ℝ := 32 * (C₁m : ℝ) / c_const
  have hγ_ge : 1 ≤ γ := by
    have h1 : (1 : ℝ) ≤ (C₁m : ℝ) := by exact_mod_cast hC₁m
    have h2 : c_const ≤ 1 := by
      dsimp only [c_const]; rw [div_le_one (by positivity)]; linarith
    dsimp only [γ]
    rw [le_div_iff₀ hc_pos]
    linarith
  have hγ_pos : 0 < γ := by linarith
  -- Scale-binned component area sum A k = ∑'_{U : dyadicLevel a₀ U = k} (jac U)⁻²
  let A : ℕ → ℝ := fun k =>
    ∑' U : ↑components,
      if dyadicLevel a₀ U = k ∧ (jac U)⁻¹ ≤ 768 * a₀ then ((jac U) ^ 2)⁻¹ else 0
  have hA_nn : ∀ k, 0 ≤ A k := fun k =>
    tsum_nonneg fun U => by split_ifs <;> positivity
  have hA_sum_bound : ∀ M : ℕ, ∑ k ∈ Finset.range M, A k ≤ ∑' U : ↑components, ((jac U) ^ 2)⁻¹ := by
    intro M
    have hsumm_k : ∀ k ∈ Finset.range M,
        Summable (fun U : ↑components =>
          if dyadicLevel a₀ U = k ∧ (jac U)⁻¹ ≤ 768 * a₀ then ((jac U) ^ 2)⁻¹ else 0) := by
      intro k _
      refine Summable.of_nonneg_of_le (fun U => by split_ifs <;> positivity) (fun U => ?_)
        summable_inv_jac_sq
      split_ifs <;> [exact le_rfl; positivity]
    rw [← Summable.tsum_finsetSum hsumm_k]
    refine Summable.tsum_le_tsum (fun U => ?_)
      (summable_sum hsumm_k) summable_inv_jac_sq
    by_cases hU : (jac U)⁻¹ ≤ 768 * a₀
    · by_cases hk : dyadicLevel a₀ U < M
      · have heq : ∑ k ∈ Finset.range M,
            (if dyadicLevel a₀ U = k ∧ (jac U)⁻¹ ≤ 768 * a₀ then ((jac U) ^ 2)⁻¹ else 0) =
            ((jac U) ^ 2)⁻¹ := by
          rw [Finset.sum_eq_single (dyadicLevel a₀ U)]
          · simp [hU]
          · intro b _ hb; simp [hb.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
        rw [heq]
      · have heq : ∑ k ∈ Finset.range M,
            (if dyadicLevel a₀ U = k ∧ (jac U)⁻¹ ≤ 768 * a₀ then ((jac U) ^ 2)⁻¹ else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk' => ?_
          have hne : dyadicLevel a₀ U ≠ k := by
            intro h; exact hk (h ▸ Finset.mem_range.mp hk')
          simp [hne]
        rw [heq]; positivity
    · have heq : ∑ k ∈ Finset.range M,
          (if dyadicLevel a₀ U = k ∧ (jac U)⁻¹ ≤ 768 * a₀ then ((jac U) ^ 2)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => by simp [hU]
      rw [heq]; positivity
  -- Cutoff level d n = ⌈log₂(γ * env(n))⌉ and K n = 4n + d n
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
    have hpos1 : 0 < γ * shellBudgetEnvelope B (n + 1) :=
      mul_pos hγ_pos (shellBudgetEnvelope_pos hB1 (n + 1))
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
      rw [Nat.ceil_le]
      push_cast
      linarith [Nat.le_ceil (Real.logb 2 (γ * shellBudgetEnvelope B (n + 1)))]
    dsimp only [K]
    omega
  -- Per-scale inequality: (c_const / (4 * π * γ)) * volume.real E / env(n) ≤ (9 / 8) * ∑_{k=4n}^{K n} 2^{k - K n} A k
  have hscale_bound : ∀ n : ℕ,
      (c_const / (4 * Real.pi * γ)) * volume.real E * (shellBudgetEnvelope B n)⁻¹ ≤
        (9 / 8 : ℝ) * ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k := by
    intro n
    set s : ℝ := 48 * a₀ * ((16 : ℝ)⁻¹) ^ n
    have hs_pos : 0 < s := by positivity
    -- Finite set of active grid squares covering E
    set M_R : ℤ := ⌈(R : ℝ) / s⌉ + 1
    let box : Finset (ℤ × ℤ) := Finset.Icc (-M_R) M_R ×ˢ Finset.Icc (-M_R) M_R
    classical
    let G : Finset (ℤ × ℤ) := box.filter fun p => (gridSq s p ∩ E).Nonempty
    have hE_cover : E ⊆ ⋃ p ∈ G, gridSq s p := by
      intro c hc
      let p : ℤ × ℤ := (⌊c.re / s⌋, ⌊c.im / s⌋)
      have hcp : c ∈ gridSq s p := mem_gridSq_floor hs_pos c
      have hbox : p ∈ box := by
        have hnorm : ‖c‖ < (R : ℝ) := hc.1
        have hre_lt : |c.re| < (R : ℝ) := (Complex.abs_re_le_norm c).trans_lt hnorm
        have him_lt : |c.im| < (R : ℝ) := (Complex.abs_im_le_norm c).trans_lt hnorm
        have hre_div : |c.re / s| < (R : ℝ) / s := by
          rw [abs_div, abs_of_pos hs_pos]; exact div_lt_div_of_pos_right hre_lt hs_pos
        have him_div : |c.im / s| < (R : ℝ) / s := by
          rw [abs_div, abs_of_pos hs_pos]; exact div_lt_div_of_pos_right him_lt hs_pos
        have hbound : ∀ t : ℝ, |t| < (R : ℝ) / s → -M_R ≤ ⌊t⌋ ∧ ⌊t⌋ ≤ M_R := by
          intro t ht
          have h1 : t < (R : ℝ) / s := (le_abs_self t).trans_lt ht
          have h2 : -((R : ℝ) / s) < t := by linarith [(neg_le_abs t).trans_lt ht]
          constructor
          · have hlt : ((-M_R : ℤ) : ℝ) < t := by
              push_cast [M_R]
              linarith [Int.le_ceil ((R : ℝ) / s)]
            exact Int.le_floor.mpr hlt.le
          · have hle : ⌊t⌋ ≤ ⌈(R : ℝ) / s⌉ :=
              Int.floor_le_iff.mpr (by linarith [Int.le_ceil ((R : ℝ) / s)])
            dsimp only [M_R]; omega
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨hbound _ hre_div, hbound _ him_div⟩
      exact mem_biUnion (Finset.mem_filter.mpr ⟨hbox, ⟨c, hcp, hc⟩⟩) hcp
    have hvol_G : volume.real E ≤ Real.pi * (G.card : ℝ) * s ^ 2 := by
      have h1 : volume E ≤ ∑ p ∈ G, volume (gridSq s p) :=
        (measure_mono hE_cover).trans (measure_biUnion_finset_le G _)
      have h2 : ∑ p ∈ G, volume (gridSq s p) ≤ (G.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * s ^ 2) := by
        calc ∑ p ∈ G, volume (gridSq s p)
            ≤ ∑ _p ∈ G, ENNReal.ofReal (Real.pi * s ^ 2) :=
              Finset.sum_le_sum fun p _ => volume_gridSq_le hs_pos p
          _ = (G.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * s ^ 2) := by
              simp [nsmul_eq_mul]
      have hle := h1.trans h2
      have hfin_rhs : (G.card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * s ^ 2) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
      have htr := ENNReal.toReal_mono hfin_rhs hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at htr
      rw [Measure.real]; linarith
    -- For each p ∈ G, choose witness c_p ∈ gridSq s p ∩ E and extract head components
    have hsq_bound : ∀ p : ℤ × ℤ, p ∈ G →
        ∃ (S_p : Finset ↑components),
          (∀ U ∈ S_p, dyadicLevel a₀ U ∈ Finset.Icc (4 * n) (K n) ∧
            (jac U)⁻¹ ≤ 768 * a₀ ∧
            ⌊(central U).val.re / s⌋ - 1 ≤ p.1 ∧ p.1 ≤ ⌊(central U).val.re / s⌋ + 1 ∧
            ⌊(central U).val.im / s⌋ - 1 ≤ p.2 ∧ p.2 ≤ ⌊(central U).val.im / s⌋ + 1) ∧
          (c_const / 2) * s ^ 2 ≤
            ∑ k ∈ Finset.Icc (4 * n) (K n),
              ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) *
                ∑ U ∈ S_p.filter (fun U => dyadicLevel a₀ U = k), ((jac U) ^ 2)⁻¹ := by
      intro p hp
      obtain ⟨c, hcp, hcE⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨_, C₀, r₀, C₁, hC₀_ge, hC₀_le, hr₀_ge, hr₀_lt, hC₁_ge, hC₁_le,
        m, V, hm1, hmB, hinj, hball, hlower⟩ := hcE
      set rn : ℝ := r₀ * ((16 : ℝ)⁻¹) ^ n
      have hrn_ge : s / 48 ≤ rn := by
        dsimp only [s, rn, a₀]
        have h1 : (48 * (16 : ℝ) ^ j * ((16 : ℝ)⁻¹) ^ n) / 48 = (16 : ℝ) ^ j * ((16 : ℝ)⁻¹) ^ n := by
          ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hr₀_ge (by positivity)
      have hrn_lt : 3 * rn < s := by
        dsimp only [s, rn, a₀]
        have h16 : (16 : ℝ) ^ (j + 1) = 16 * (16 : ℝ) ^ j := by
          rw [zpow_add_one₀ (by norm_num : (16 : ℝ) ≠ 0), mul_comm]
        have : r₀ < 16 * (16 : ℝ) ^ j := by linarith
        nlinarith [pow_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 16)) n]
      have hrn_pos : 0 < rn := by linarith
      -- Every component V n i has dist c (central U) ∈ (rn / 4, 3 * rn) and (jac U)⁻¹ < 16 * s
      have hV_prop : ∀ i : Fin (m n),
          let U := V n i.castSucc
          rn / 4 < dist c (central U).val ∧ dist c (central U).val < 3 * rn ∧
          (jac U)⁻¹ ≤ 16 * s := by
        intro i
        set U := V n i.castSucc
        have hjac := jac_pos U
        have hmem_center : (central U).val ∈ ball (central U).val (1 / (4 * jac U)) :=
          Metric.mem_ball_self (by positivity)
        have hcenter := (hball n i hmem_center).2
        refine ⟨hcenter.1, hcenter.2, ?_⟩
        -- Radius bound: ball u (1/(4*jac)) ⊆ {z | dist c z < 3*rn} implies 1/(4*jac) ≤ 6*rn
        have hrad_le : 1 / (4 * jac U) ≤ 6 * rn := by
          by_contra hgt
          push Not at hgt
          let z : ℂ := (central U).val + ((6 * rn : ℝ) : ℂ)
          have hz_ball : z ∈ ball (central U).val (1 / (4 * jac U)) := by
            rw [Metric.mem_ball, Complex.dist_eq]
            dsimp only [z]
            rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact hgt
          have hz_dist : dist c z < 3 * rn := (hball n i hz_ball).2.2
          have htri : dist (central U).val z ≤ dist (central U).val c + dist c z :=
            dist_triangle _ _ _
          have hdz : dist (central U).val z = 6 * rn := by
            rw [Complex.dist_eq]; dsimp only [z]
            rw [sub_add_cancel_left, norm_neg, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
          rw [dist_comm (central U).val c] at htri
          have hcu : dist c (central U).val < 3 * rn := hcenter.2
          linarith [hcu, hz_dist, htri, hdz]
        have hinv_le : (jac U)⁻¹ ≤ 24 * rn := by
          have heq : (jac U)⁻¹ = 4 * (1 / (4 * jac U)) := by field_simp [hjac.ne']
          linarith
        linarith
      -- Lower bound on ∑ i, (jac (V n i))⁻¹ ≥ c_const * s
      have hsum_rho : c_const * s ≤ ∑ i : Fin (m n), (jac (V n i.castSucc))⁻¹ := by
        have h1 : 1 / (4 * C₀m) ≤ ∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹ := by
          have hle : 1 / (4 * C₀m) ≤ 1 / (4 * C₀) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          exact hle.trans (hlower n)
        have hterm : ∀ i : Fin (m n),
            (Real.sqrt (score c (V n i.castSucc)))⁻¹ ≤ (192 / s) * (jac (V n i.castSucc))⁻¹ := by
          intro i
          set U := V n i.castSucc
          have hjac := jac_pos U
          have hd_gt := (hV_prop i).1
          have hd_pos : 0 < dist c (central U).val := by linarith
          have hsq : Real.sqrt (score c U) = dist c (central U).val * jac U := by
            unfold score
            exact Real.sqrt_sq (by positivity)
          rw [hsq, mul_inv, mul_comm ((dist c (central U).val)⁻¹)]
          have hd_inv : (dist c (central U).val)⁻¹ ≤ 192 / s := by
            rw [inv_eq_one_div, div_le_div_iff₀ hd_pos hs_pos]
            linarith
          rw [mul_comm (192 / s)]
          exact mul_le_mul_of_nonneg_left hd_inv (by positivity)
        have h2 : 1 / (4 * C₀m) ≤ (192 / s) * ∑ i : Fin (m n), (jac (V n i.castSucc))⁻¹ := by
          calc 1 / (4 * C₀m)
              ≤ ∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹ := h1
            _ ≤ ∑ i : Fin (m n), (192 / s) * (jac (V n i.castSucc))⁻¹ :=
                Finset.sum_le_sum fun i _ => hterm i
            _ = (192 / s) * ∑ i : Fin (m n), (jac (V n i.castSucc))⁻¹ :=
                (Finset.mul_sum _ _ _).symm
        have h3 : c_const * s = (1 / (4 * C₀m)) / (192 / s) := by
          have hC₀m_ne : C₀m ≠ 0 := by linarith
          dsimp only [c_const]; field_simp [hs_pos.ne', hC₀m_ne]; ring
        rw [h3, div_le_iff₀ (by positivity)]
        linarith
      -- Split Fin (m n) into tail (dyadicLevel > K n) and head (dyadicLevel ≤ K n)
      let H_idx : Finset (Fin (m n)) :=
        Finset.univ.filter fun i => dyadicLevel a₀ (V n i.castSucc) ≤ K n
      let T_idx : Finset (Fin (m n)) :=
        Finset.univ.filter fun i => ¬(dyadicLevel a₀ (V n i.castSucc) ≤ K n)
      have h16s_eq : 16 * s = 768 * a₀ * (2⁻¹ : ℝ) ^ (4 * n) := by
        dsimp only [s]
        have hpow : ((16 : ℝ)⁻¹) ^ n = (2⁻¹ : ℝ) ^ (4 * n) := by
          rw [pow_mul]; congr 1; norm_num
        rw [hpow]; ring
      have h16s_le : 16 * s ≤ 768 * a₀ := by
        rw [h16s_eq]
        have hle : (2⁻¹ : ℝ) ^ (4 * n) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        nlinarith
      -- Tail sum ≤ (c_const / 2) * s
      have htail_le : ∑ i ∈ T_idx, (jac (V n i.castSucc))⁻¹ ≤ (c_const / 2) * s := by
        have hterm_T : ∀ i ∈ T_idx,
            (jac (V n i.castSucc))⁻¹ ≤ 16 * s * (2⁻¹ : ℝ) ^ (d n + 1) := by
          intro i hi
          have hgt : K n + 1 ≤ dyadicLevel a₀ (V n i.castSucc) := by
            have := (Finset.mem_filter.mp hi).2; omega
          have hle_768 : (jac (V n i.castSucc))⁻¹ ≤ 768 * a₀ := (hV_prop i).2.2.trans h16s_le
          have hbd := (dyadicLevel_bounds ha₀ hle_768).2
          have hpow_le : (2⁻¹ : ℝ) ^ (dyadicLevel a₀ (V n i.castSucc)) ≤
              (2⁻¹ : ℝ) ^ (K n + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hgt
          calc (jac (V n i.castSucc))⁻¹
              ≤ 768 * a₀ * (2⁻¹ : ℝ) ^ (dyadicLevel a₀ (V n i.castSucc)) := hbd
            _ ≤ 768 * a₀ * (2⁻¹ : ℝ) ^ (K n + 1) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = 16 * s * (2⁻¹ : ℝ) ^ (d n + 1) := by
                rw [h16s_eq]; dsimp only [K]
                rw [show 4 * n + d n + 1 = 4 * n + (d n + 1) by omega, pow_add]; ring
        calc ∑ i ∈ T_idx, (jac (V n i.castSucc))⁻¹
            ≤ ∑ _i ∈ T_idx, (16 * s * (2⁻¹ : ℝ) ^ (d n + 1)) :=
              Finset.sum_le_sum hterm_T
          _ = (T_idx.card : ℝ) * (16 * s * (2⁻¹ : ℝ) ^ (d n + 1)) := by simp [nsmul_eq_mul]
          _ ≤ (C₁m : ℝ) * shellBudgetEnvelope B n * (16 * s * (2⁻¹ : ℝ) ^ (d n + 1)) := by
              have hcard : (T_idx.card : ℝ) ≤ (C₁m : ℝ) * shellBudgetEnvelope B n := by
                have h1 : T_idx.card ≤ m n := (Finset.card_le_univ _).trans (by simp)
                have h2 : m n ≤ C₁m * B n := (hmB n).trans (Nat.mul_le_mul_right _ hC₁_le)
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
      -- Hence head sum ≥ (c_const / 2) * s
      have hhead_ge : (c_const / 2) * s ≤ ∑ i ∈ H_idx, (jac (V n i.castSucc))⁻¹ := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (m n) => dyadicLevel a₀ (V n i.castSucc) ≤ K n)
          (fun i : Fin (m n) => (jac (V n i.castSucc))⁻¹)).symm
        change ∑ i : Fin (m n), (jac (V n i.castSucc))⁻¹ =
          (∑ i ∈ H_idx, (jac (V n i.castSucc))⁻¹) + (∑ i ∈ T_idx, (jac (V n i.castSucc))⁻¹) at hsplit
        linarith
      -- Define S_p as the image of H_idx under i ↦ V n i.castSucc
      let S_p : Finset ↑components := H_idx.image fun i => V n i.castSucc
      refine ⟨S_p, ?_, ?_⟩
      · intro U hU
        obtain ⟨i, hiH, rfl⟩ := Finset.mem_image.mp hU
        have hle_K : dyadicLevel a₀ (V n i.castSucc) ≤ K n := (Finset.mem_filter.mp hiH).2
        have hle_16s : (jac (V n i.castSucc))⁻¹ ≤ 16 * s := (hV_prop i).2.2
        have hle_768 : (jac (V n i.castSucc))⁻¹ ≤ 768 * a₀ := hle_16s.trans h16s_le
        have hge_4n : 4 * n ≤ dyadicLevel a₀ (V n i.castSucc) := by
          have hbd := (dyadicLevel_bounds ha₀ hle_768).1
          rw [h16s_eq] at hle_16s
          have hlt : (2⁻¹ : ℝ) ^ (dyadicLevel a₀ (V n i.castSucc) + 1) < (2⁻¹ : ℝ) ^ (4 * n) := by
            have := hbd.trans_le hle_16s
            exact lt_of_mul_lt_mul_left this (by positivity : (0 : ℝ) ≤ 768 * a₀)
          by_contra hlt4
          push Not at hlt4
          have hge : (2⁻¹ : ℝ) ^ (4 * n) ≤ (2⁻¹ : ℝ) ^ (dyadicLevel a₀ (V n i.castSucc) + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          linarith
        -- Grid proximity: |p.1 - ⌊u.re / s⌋| ≤ 1 and |p.2 - ⌊u.im / s⌋| ≤ 1
        have hdist_s : dist c (central (V n i.castSucc)).val < s :=
          (hV_prop i).2.1.trans hrn_lt
        have hre_dist : |c.re - (central (V n i.castSucc)).val.re| < s := by
          have := Complex.abs_re_le_norm (c - (central (V n i.castSucc)).val)
          rw [Complex.sub_re] at this
          exact this.trans_lt (by rwa [← Complex.dist_eq])
        have him_dist : |c.im - (central (V n i.castSucc)).val.im| < s := by
          have := Complex.abs_im_le_norm (c - (central (V n i.castSucc)).val)
          rw [Complex.sub_im] at this
          exact this.trans_lt (by rwa [← Complex.dist_eq])
        have hprox : ∀ (u_coord c_coord : ℝ) (p_idx : ℤ),
            (p_idx : ℝ) * s ≤ c_coord → c_coord < ((p_idx : ℝ) + 1) * s →
            |c_coord - u_coord| < s →
            ⌊u_coord / s⌋ - 1 ≤ p_idx ∧ p_idx ≤ ⌊u_coord / s⌋ + 1 := by
          intro u_c c_c p_i hlo hhi hdiff
          have h1 : c_c - u_c < s := (le_abs_self _).trans_lt hdiff
          have h2 : u_c - c_c < s := by linarith [(neg_le_abs (c_c - u_c)).trans_lt hdiff]
          have hu_gt : ((p_i : ℝ) - 1) * s < u_c := by linarith
          have hu_lt : u_c < ((p_i : ℝ) + 2) * s := by linarith
          have hdiv_gt : (p_i : ℝ) - 1 < u_c / s := (lt_div_iff₀ hs_pos).mpr hu_gt
          have hdiv_lt : u_c / s < (p_i : ℝ) + 2 := (div_lt_iff₀ hs_pos).mpr hu_lt
          have hfl_le : (⌊u_c / s⌋ : ℝ) ≤ u_c / s := Int.floor_le _
          have hfl_gt : u_c / s < (⌊u_c / s⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          constructor
          · have : (⌊u_c / s⌋ : ℝ) < (p_i : ℝ) + 2 := hfl_le.trans_lt hdiv_lt
            have : ⌊u_c / s⌋ < p_i + 2 := by exact_mod_cast this
            omega
          · have : (p_i : ℝ) - 1 < (⌊u_c / s⌋ : ℝ) + 1 := hdiv_gt.trans hfl_gt
            have : p_i - 1 < ⌊u_c / s⌋ + 1 := by exact_mod_cast this
            omega
        have hpx := hprox _ _ p.1 hcp.1 hcp.2.1 hre_dist
        have hpy := hprox _ _ p.2 hcp.2.2.1 hcp.2.2.2 him_dist
        exact ⟨Finset.mem_Icc.mpr ⟨hge_4n, hle_K⟩, hle_768, hpx.1, hpx.2, hpy.1, hpy.2⟩
      · -- Multiply hhead_ge by s and bound each U ∈ S_p by (2^(k+1-4n) / 16) * (jac U)⁻²
        have hsum_img : ∑ i ∈ H_idx, (jac (V n i.castSucc))⁻¹ = ∑ U ∈ S_p, (jac U)⁻¹ := by
          exact (Finset.sum_image (f := fun U : ↑components => (jac U)⁻¹) (fun a _ b _ h => hinj n h)).symm
        have hhead_s : (c_const / 2) * s ^ 2 ≤ ∑ U ∈ S_p, s * (jac U)⁻¹ := by
          rw [← Finset.mul_sum, ← hsum_img]
          nlinarith [hhead_ge]
        have hfiber : ∑ U ∈ S_p, s * (jac U)⁻¹ =
            ∑ k ∈ Finset.Icc (4 * n) (K n),
              ∑ U ∈ S_p.filter (fun U => dyadicLevel a₀ U = k), s * (jac U)⁻¹ := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun U => dyadicLevel a₀ U)]
          intro U hU
          obtain ⟨i, hiH, rfl⟩ := Finset.mem_image.mp hU
          have hle_K : dyadicLevel a₀ (V n i.castSucc) ≤ K n := (Finset.mem_filter.mp hiH).2
          have hle_16s : (jac (V n i.castSucc))⁻¹ ≤ 16 * s := (hV_prop i).2.2
          have hle_768 : (jac (V n i.castSucc))⁻¹ ≤ 768 * a₀ := hle_16s.trans h16s_le
          have hge_4n : 4 * n ≤ dyadicLevel a₀ (V n i.castSucc) := by
            have hbd := (dyadicLevel_bounds ha₀ hle_768).1
            rw [h16s_eq] at hle_16s
            have hlt : (2⁻¹ : ℝ) ^ (dyadicLevel a₀ (V n i.castSucc) + 1) < (2⁻¹ : ℝ) ^ (4 * n) :=
              lt_of_mul_lt_mul_left (hbd.trans_le hle_16s) (by positivity : (0 : ℝ) ≤ 768 * a₀)
            by_contra hlt4; push Not at hlt4
            exact absurd hlt (not_lt.mpr (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)))
          exact Finset.mem_Icc.mpr ⟨hge_4n, hle_K⟩
        rw [hfiber] at hhead_s
        refine hhead_s.trans (Finset.sum_le_sum fun k hk => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun U hUk => ?_
        have hU_Sp : U ∈ S_p := (Finset.mem_filter.mp hUk).1
        have hU_k : dyadicLevel a₀ U = k := (Finset.mem_filter.mp hUk).2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU_Sp
        have hle_768 : (jac (V n i.castSucc))⁻¹ ≤ 768 * a₀ := (hV_prop i).2.2.trans h16s_le
        have hbd := (dyadicLevel_bounds ha₀ hle_768).1
        rw [hU_k] at hbd
        have hk_ge : 4 * n ≤ k := (Finset.mem_Icc.mp hk).1
        have hlo : 16 * s * (2⁻¹ : ℝ) ^ (k + 1 - 4 * n) < (jac (V n i.castSucc))⁻¹ := by
          have heq : 768 * a₀ * (2⁻¹ : ℝ) ^ (k + 1) = 16 * s * (2⁻¹ : ℝ) ^ (k + 1 - 4 * n) := by
            rw [h16s_eq]
            rw [show 768 * a₀ * (2⁻¹ : ℝ) ^ (4 * n) * (2⁻¹ : ℝ) ^ (k + 1 - 4 * n) =
              768 * a₀ * ((2⁻¹ : ℝ) ^ (4 * n) * (2⁻¹ : ℝ) ^ (k + 1 - 4 * n)) by ring,
              ← pow_add, show 4 * n + (k + 1 - 4 * n) = k + 1 by omega]
          rwa [heq] at hbd
        have hjac := jac_pos (V n i.castSucc)
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1 - 4 * n) := by positivity
        rw [inv_pow] at hlo
        have h1 : s * (jac (V n i.castSucc))⁻¹ ≤
            ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * ((jac (V n i.castSucc)) ^ 2)⁻¹ := by
          have hlo' : 16 * s < (jac (V n i.castSucc))⁻¹ * (2 : ℝ) ^ (k + 1 - 4 * n) := by
            rwa [mul_inv_lt_iff₀ hpow_pos] at hlo
          have hmul := mul_lt_mul_of_pos_right hlo' (inv_pos.mpr hjac)
          have hrw : ((jac (V n i.castSucc))⁻¹ * (2 : ℝ) ^ (k + 1 - 4 * n)) * (jac (V n i.castSucc))⁻¹ =
              (2 : ℝ) ^ (k + 1 - 4 * n) * ((jac (V n i.castSucc)) ^ 2)⁻¹ := by
            rw [sq, mul_inv]; ring
          rw [hrw] at hmul
          linarith
        exact h1
    -- Choose S_p for each p ∈ G
    choose S hS_prop hS_bound using hsq_bound
    -- Sum hS_bound over p ∈ G
    have hsum_G : (c_const / 2) * (G.card : ℝ) * s ^ 2 ≤
        ∑ k ∈ Finset.Icc (4 * n) (K n),
          ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (9 * A k) := by
      have h1 : (c_const / 2) * (G.card : ℝ) * s ^ 2 ≤
          ∑ p ∈ G.attach, ∑ k ∈ Finset.Icc (4 * n) (K n),
            ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) *
              ∑ U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k), ((jac U) ^ 2)⁻¹ := by
        calc (c_const / 2) * (G.card : ℝ) * s ^ 2
            = ∑ _p ∈ G.attach, ((c_const / 2) * s ^ 2) := by
                simp [nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun p _ => hS_bound p.1 p.2
      rw [Finset.sum_comm] at h1
      refine h1.trans (Finset.sum_le_sum fun k hk => ?_)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- Bound ∑_{p ∈ G} ∑_{U ∈ (S p).filter (level = k)} (jac U)⁻² ≤ 9 * A k
      let U_all : Finset ↑components :=
        G.attach.biUnion fun p => (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k)
      have hswap : ∑ p ∈ G.attach,
          ∑ U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k), ((jac U) ^ 2)⁻¹ =
          ∑ U ∈ U_all,
            ((G.attach.filter fun p => U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k)).card : ℝ) *
              ((jac U) ^ 2)⁻¹ := by
        calc ∑ p ∈ G.attach,
              ∑ U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k), ((jac U) ^ 2)⁻¹
            = ∑ p ∈ G.attach, ∑ U ∈ U_all,
                if U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k) then ((jac U) ^ 2)⁻¹ else 0 := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [← Finset.sum_filter]
                congr 1
                ext U
                simp only [Finset.mem_filter, U_all, Finset.mem_biUnion, Finset.mem_attach, true_and]
                exact ⟨fun h => ⟨⟨p, h⟩, h⟩, fun ⟨_, h⟩ => h⟩
          _ = ∑ U ∈ U_all, ∑ p ∈ G.attach,
                if U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k) then ((jac U) ^ 2)⁻¹ else 0 :=
                Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun U _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hcard9 : ∀ U ∈ U_all,
          (G.attach.filter fun p => U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k)).card ≤ 9 := by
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
            U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k)).card ≤ nbr.card := by
          refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) (fun a _ b _ h => Subtype.ext h)
          have hmem := (Finset.mem_filter.mp hp).2
          have hU_S := (Finset.mem_filter.mp hmem).1
          have hpr := hS_prop p.1 p.2 U hU_S
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨⟨hpr.2.2.1, hpr.2.2.2.1⟩, ⟨hpr.2.2.2.2.1, hpr.2.2.2.2.2⟩⟩
        exact hinj_sub.trans_eq hnbr_card
      calc ∑ U ∈ U_all,
            ((G.attach.filter fun p => U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k)).card : ℝ) *
              ((jac U) ^ 2)⁻¹
          ≤ ∑ U ∈ U_all, (9 : ℝ) * ((jac U) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum fun U hU => ?_
              have h9 : ((G.attach.filter fun p =>
                  U ∈ (S p.1 p.2).filter (fun U => dyadicLevel a₀ U = k)).card : ℝ) ≤ 9 := by
                exact_mod_cast hcard9 U hU
              exact mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = 9 * ∑ U ∈ U_all, ((jac U) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ 9 * A k := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hsumm_Ak : Summable (fun U : ↑components =>
                  if dyadicLevel a₀ U = k ∧ (jac U)⁻¹ ≤ 768 * a₀ then ((jac U) ^ 2)⁻¹ else 0) :=
                Summable.of_nonneg_of_le (fun U => by split_ifs <;> positivity)
                  (fun U => by split_ifs <;> [exact le_rfl; positivity]) summable_inv_jac_sq
              calc ∑ U ∈ U_all, ((jac U) ^ 2)⁻¹
                  = ∑ U ∈ U_all,
                      if dyadicLevel a₀ U = k ∧ (jac U)⁻¹ ≤ 768 * a₀ then ((jac U) ^ 2)⁻¹ else 0 := by
                      refine Finset.sum_congr rfl fun U hU => ?_
                      obtain ⟨p, _, hUp⟩ := Finset.mem_biUnion.mp hU
                      have hU_S := (Finset.mem_filter.mp hUp).1
                      have hU_k := (Finset.mem_filter.mp hUp).2
                      have hU_768 := (hS_prop p.1 p.2 U hU_S).2.1
                      simp [hU_k, hU_768]
                _ ≤ A k :=
                      Summable.sum_le_tsum U_all (fun U _ => by split_ifs <;> positivity) hsumm_Ak
    -- Divide hsum_G by (2 ^ (d n) * Real.pi) and combine with hvol_G and h2d_le
    have hvol_comb : (c_const / (2 * Real.pi)) * volume.real E ≤
        ∑ k ∈ Finset.Icc (4 * n) (K n), ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (9 * A k) := by
      have h1 : (c_const / (2 * Real.pi)) * volume.real E ≤ (c_const / 2) * (G.card : ℝ) * s ^ 2 := by
        have := mul_le_mul_of_nonneg_left hvol_G (by positivity : (0 : ℝ) ≤ c_const / (2 * Real.pi))
        have hrw : (c_const / (2 * Real.pi)) * (Real.pi * (G.card : ℝ) * s ^ 2) =
            (c_const / 2) * (G.card : ℝ) * s ^ 2 := by
          field_simp [Real.pi_pos.ne']
        linarith
      exact h1.trans hsum_G
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (d n) := by positivity
    have hdiv_2d := div_le_div_of_nonneg_right hvol_comb h2d_pos.le
    have hlhs : (c_const / (4 * Real.pi * γ)) * volume.real E * (shellBudgetEnvelope B n)⁻¹ ≤
        ((c_const / (2 * Real.pi)) * volume.real E) / (2 : ℝ) ^ (d n) := by
      have h2le := h2d_le n
      rw [le_div_iff₀ h2d_pos]
      have hvol_nn : 0 ≤ volume.real E := ENNReal.toReal_nonneg
      have henv_pos : 0 < shellBudgetEnvelope B n := shellBudgetEnvelope_pos hB1 n
      have hmul := mul_le_mul_of_nonneg_left h2le
        (by positivity : (0 : ℝ) ≤ (c_const / (4 * Real.pi * γ)) * volume.real E * (shellBudgetEnvelope B n)⁻¹)
      have henv_ne : shellBudgetEnvelope B n ≠ 0 := (shellBudgetEnvelope_pos hB1 n).ne'
      have hrw : (c_const / (4 * Real.pi * γ)) * volume.real E * (shellBudgetEnvelope B n)⁻¹ *
          (2 * γ * shellBudgetEnvelope B n) = (c_const / (2 * Real.pi)) * volume.real E := by
        field_simp [Real.pi_pos.ne', hγ_pos.ne', henv_ne]
        ring
      linarith
    have hrhs : (∑ k ∈ Finset.Icc (4 * n) (K n),
          ((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (9 * A k)) / (2 : ℝ) ^ (d n) =
        (9 / 8 : ℝ) * ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 4 * n ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ K n := (Finset.mem_Icc.mp hk).2
      have hpow_eq : (2 : ℝ) ^ (k + 1 - 4 * n) / (2 : ℝ) ^ (d n) = 2 * (2⁻¹ : ℝ) ^ (K n - k) := by
        rw [inv_pow, eq_comm, mul_inv_eq_iff_eq_mul₀ (by positivity), div_mul_eq_mul_div,
          eq_div_iff h2d_pos.ne']
        have hadd : (k + 1 - 4 * n) + (K n - k) = d n + 1 := by dsimp only [K] at hk2 ⊢; omega
        calc 2 * (2 : ℝ) ^ (d n)
            = (2 : ℝ) ^ (d n + 1) := by rw [pow_succ, mul_comm]
          _ = (2 : ℝ) ^ ((k + 1 - 4 * n) + (K n - k)) := by rw [hadd]
          _ = (2 : ℝ) ^ (k + 1 - 4 * n) * (2 : ℝ) ^ (K n - k) := pow_add 2 _ _
      calc (((2 : ℝ) ^ (k + 1 - 4 * n) / 16) * (9 * A k)) / (2 : ℝ) ^ (d n)
          = (9 / 16) * ((2 : ℝ) ^ (k + 1 - 4 * n) / (2 : ℝ) ^ (d n)) * A k := by ring
        _ = (9 / 16) * (2 * (2⁻¹ : ℝ) ^ (K n - k)) * A k := by rw [hpow_eq]
        _ = (9 / 8) * ((2⁻¹ : ℝ) ^ (K n - k) * A k) := by ring
    linarith
  -- Sum hscale_bound over n ∈ Finset.range N and swap sums using StrictMono K
  have hpartial_bound : ∀ N : ℕ,
      (c_const / (4 * Real.pi * γ)) * volume.real E *
          (∑ n ∈ Finset.range N, (shellBudgetEnvelope B n)⁻¹) ≤
        (9 / 4 : ℝ) * ∑' U : ↑components, ((jac U) ^ 2)⁻¹ := by
    intro N
    have hsumN : (c_const / (4 * Real.pi * γ)) * volume.real E *
          (∑ n ∈ Finset.range N, (shellBudgetEnvelope B n)⁻¹) ≤
        (9 / 8 : ℝ) * ∑ n ∈ Finset.range N,
          ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => hscale_bound n
    set M : ℕ := K N + 1
    have hle_M : ∀ n ∈ Finset.range N, Finset.Icc (4 * n) (K n) ⊆ Finset.range M := by
      intro n hn k hk
      rw [Finset.mem_range]
      have hKn : K n < K N := hK_strict (Finset.mem_range.mp hn)
      have hk_le : k ≤ K n := (Finset.mem_Icc.mp hk).2
      omega
    have hswapN : ∑ n ∈ Finset.range N,
          ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k ≤
        ∑ k ∈ Finset.range M, (2 : ℝ) * A k := by
      calc ∑ n ∈ Finset.range N,
            ∑ k ∈ Finset.Icc (4 * n) (K n), (2⁻¹ : ℝ) ^ (K n - k) * A k
          = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range M,
              if k ∈ Finset.Icc (4 * n) (K n) then (2⁻¹ : ℝ) ^ (K n - k) * A k else 0 := by
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [← Finset.sum_filter]
              congr 1
              ext k
              simp only [Finset.mem_filter]
              exact ⟨fun h => ⟨hle_M n hn h, h⟩, fun ⟨_, h⟩ => h⟩
        _ = ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range N,
              if k ∈ Finset.Icc (4 * n) (K n) then (2⁻¹ : ℝ) ^ (K n - k) * A k else 0 :=
              Finset.sum_comm
        _ ≤ ∑ k ∈ Finset.range M, (2 : ℝ) * A k := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [← Finset.sum_filter, ← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right ?_ (hA_nn k)
              -- Since K is strictly monotone, n ↦ K n - k is injective on {n | k ≤ K n}
              let S_k := (Finset.range N).filter fun n => k ∈ Finset.Icc (4 * n) (K n)
              have hinj_Sk : Set.InjOn (fun n => K n - k) (S_k : Set ℕ) := by
                intro a ha b hb hab
                have hka : k ≤ K a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).2).2
                have hkb : k ≤ K b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).2).2
                dsimp only at hab
                have hKeq : K a = K b := by omega
                exact hK_strict.injective hKeq
              calc ∑ n ∈ S_k, (2⁻¹ : ℝ) ^ (K n - k)
                  = ∑ j ∈ S_k.image (fun n => K n - k), (2⁻¹ : ℝ) ^ j :=
                    (Finset.sum_image hinj_Sk).symm
                _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ) ^ j :=
                    Summable.sum_le_tsum _ (fun _ _ => by positivity)
                      (summable_geometric_of_lt_one (by positivity) (by norm_num))
                _ = 2 := by
                    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
    calc (c_const / (4 * Real.pi * γ)) * volume.real E *
            (∑ n ∈ Finset.range N, (shellBudgetEnvelope B n)⁻¹)
        ≤ (9 / 8 : ℝ) * ∑ k ∈ Finset.range M, (2 : ℝ) * A k :=
          hsumN.trans (mul_le_mul_of_nonneg_left hswapN (by norm_num))
      _ = (9 / 4 : ℝ) * ∑ k ∈ Finset.range M, A k := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (9 / 4 : ℝ) * ∑' U : ↑components, ((jac U) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (hA_sum_bound M) (by norm_num)
  -- Contradicts ¬Summable (fun n => (shellBudgetEnvelope B n)⁻¹)
  have hcoeff_pos : 0 < (c_const / (4 * Real.pi * γ)) * volume.real E := by positivity
  have hsumm : Summable (fun n : ℕ => (shellBudgetEnvelope B n)⁻¹) := by
    refine summable_of_sum_range_le (fun n => inv_nonneg.mpr (shellBudgetEnvelope_pos hB1 n).le)
      (c := ((9 / 4 : ℝ) * ∑' U : ↑components, ((jac U) ^ 2)⁻¹) /
        ((c_const / (4 * Real.pi * γ)) * volume.real E)) ?_
    intro N
    rw [le_div_iff₀ hcoeff_pos, mul_comm]
    exact hpartial_bound N
  exact hdiv hsumm

/-- Original Theorem 1 (Cell 3 — Log-Free Dyadic-Grid Shell-Budget Zero-Area Theorem):
For ANY deterministic count profile `B : ℕ → ℕ` with `1 ≤ B n` whose 8-adic smoothed envelope
`shellBudgetEnvelope B n = max_{i ≤ n} (8^{i - n} * B i)` has divergent reciprocal series
`¬Summable (fun n => (shellBudgetEnvelope B n)⁻¹)`, the shell-budget crowding set
`LogFreeShellBudgetCrowd B` has Lebesgue measure zero. Completely log-free and score-free. -/
public theorem volume_logFreeShellBudgetCrowd_eq_zero
    {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n)
    (hdiv : ¬Summable (fun n : ℕ => (shellBudgetEnvelope B n)⁻¹)) :
    volume {c : ℂ | LogFreeShellBudgetCrowd B c} = 0 := by
  have hsub : {c : ℂ | LogFreeShellBudgetCrowd B c} ⊆
      ⋃ R : ℕ, ⋃ N₀ : ℕ, ⋃ j : ℤ, logFreeSlice B R N₀ j := by
    intro c hc
    obtain ⟨C₀, r₀, C₁, hC₀, hr₀, hC₁, m, V, hm1, hmB, hinj, hball, hlower⟩ := hc
    obtain ⟨R, hR⟩ := exists_nat_gt ‖c‖
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max C₀ (C₁ : ℝ))
    have hC₀_le : C₀ ≤ (N₀ + 1 : ℝ) := (le_max_left _ _).trans (by linarith)
    have hC₁_le : C₁ ≤ N₀ + 1 := by
      have : (C₁ : ℝ) ≤ (N₀ : ℝ) := (le_max_right _ _).trans hN₀
      have : C₁ ≤ N₀ := by exact_mod_cast this
      omega
    set j : ℤ := ⌊Real.logb 16 r₀⌋
    have hj_le : (16 : ℝ) ^ j ≤ r₀ := by
      calc (16 : ℝ) ^ j = (16 : ℝ) ^ (j : ℝ) := (Real.rpow_intCast 16 j).symm
        _ ≤ (16 : ℝ) ^ Real.logb 16 r₀ :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
        _ = r₀ := Real.rpow_logb (by norm_num) (by norm_num) hr₀
    have hj_lt : r₀ < (16 : ℝ) ^ (j + 1) := by
      calc r₀ = (16 : ℝ) ^ Real.logb 16 r₀ :=
            (Real.rpow_logb (by norm_num) (by norm_num) hr₀).symm
        _ < (16 : ℝ) ^ ((j : ℝ) + 1) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.lt_floor_add_one _)
        _ = (16 : ℝ) ^ (j + 1) := by
            rw [show ((j : ℝ) + 1) = ((j + 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    exact mem_iUnion.mpr ⟨R, mem_iUnion.mpr ⟨N₀, mem_iUnion.mpr ⟨j,
      ⟨hR, C₀, r₀, C₁, hC₀, hC₀_le, hj_le, hj_lt, hC₁, hC₁_le, m, V, hm1, hmB, hinj, hball, hlower⟩⟩⟩⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun R => measure_iUnion_null fun N₀ => measure_iUnion_null fun j => ?_
  exact volume_logFreeSlice_eq_zero hB1 hdiv R N₀ j

/-- Corollary 1A (Log-Free Monotone Shell-Budget Elimination):
For EVERY monotone non-decreasing `B : ℕ → ℕ` (`1 ≤ B n`, `B n ≤ B (n + 1)`) with
`¬Summable (fun n => (B n : ℝ)⁻¹)` (covering `O(n)`, `O(n log n)`, `O(n log n log log n)`, etc.),
`LogFreeShellBudgetCrowd B` has Lebesgue measure zero. -/
public theorem volume_logFreeMonotoneShellCrowd_eq_zero
    {B : ℕ → ℕ} (hB1 : ∀ n, 1 ≤ B n) (hmono : ∀ n, B n ≤ B (n + 1))
    (hdiv : ¬Summable (fun n : ℕ => ((B n : ℝ))⁻¹)) :
    volume {c : ℂ | LogFreeShellBudgetCrowd B c} = 0 := by
  refine volume_logFreeShellBudgetCrowd_eq_zero hB1 ?_
  have heq : (fun n : ℕ => (shellBudgetEnvelope B n)⁻¹) = (fun n : ℕ => ((B n : ℝ))⁻¹) := by
    ext n; rw [shellBudgetEnvelope_eq_of_mono hmono n]
  rwa [heq]

/-- Corollary 1B (Concrete Linear-Growth Shell Crowd Elimination):
Unconditionally eliminates all linear-count shell crowds `m n ≤ C₁ * (n + 1)`, strictly surpassing
Pass 185's iterated-log threshold `m n * log(4 + m_n²) * (log log(16 + m_n²))^p`. -/
public theorem volume_linearShellCrowd_eq_zero :
    volume {c : ℂ | LogFreeShellBudgetCrowd (fun n => n + 1) c} = 0 := by
  refine volume_logFreeMonotoneShellCrowd_eq_zero (fun _ => Nat.succ_pos _)
    (fun n => Nat.le_succ (n + 1)) ?_
  intro hsumm
  have hshift : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hsumm
  exact Real.not_summable_natCast_inv hshift

/-! ### Section 2: Cells 1, 3, 4 Structural Bridges on `Periods.hidden` -/

/-- Original Theorem 2A: Cell 1 (`MacroscopicWindowPeer`) is completely disjoint from `Periods.hidden`. -/
public theorem macroscopicWindowPeer_not_mem_hidden {c : ℂ} (hmac : MacroscopicWindowPeer c) :
    c ∉ Periods.hidden := by
  intro hh
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hdist_ge : ∀ U : ↑components, Metric.infDist c Mᶜ ≤ dist c (central U).val := hmax.2.2.2
  obtain ⟨U, r, _, hr0, _, hfreq⟩ := hmac
  have hsmall : ∀ᶠ k in atTop, r k < Metric.infDist c Mᶜ / 4 :=
    hr0.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, ⟨_, hdist_lt⟩, hlt_r⟩ := (hfreq.and_eventually hsmall).exists
  linarith [hdist_ge (U k)]

/-- Original Theorem 2B: Cell 3 (`MultiScaleShellCrowd`) is completely disjoint from `Periods.hidden`. -/
public theorem multiScaleShellCrowd_not_mem_hidden {c : ℂ} (hsh : MultiScaleShellCrowd c) :
    c ∉ Periods.hidden := by
  intro hh
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hdist_ge : ∀ U : ↑components, Metric.infDist c Mᶜ ≤ dist c (central U).val := hmax.2.2.2
  obtain ⟨C₀, r₀, _, hr₀, m, V, hm1, hball, _, _, _⟩ := hsh
  have hr_tend : Tendsto (fun n : ℕ => r₀ * ((16 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ((16 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa using h0.const_mul r₀
  obtain ⟨n, hn⟩ := (hr_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Metric.infDist c Mᶜ / 3))).exists
  let i0 : Fin (m n) := ⟨0, hm1 n⟩
  have hjac := jac_pos (V n i0.castSucc)
  have hmem := (hball n i0 (Metric.mem_ball_self (by positivity))).2.2
  linarith [hdist_ge (V n i0.castSucc)]

/-- Original Theorem 2C (Cell 4 — Pointwise Log-Free Jacobian & Satellite Summability on `Periods.hidden`):
For EVERY `c ∈ Periods.hidden` with `HasFixedScalePeer c` (pointwise, zero null set, zero log factor),
there exist witnessing sequences `U, D, r` and a strictly increasing `φ : ℕ → ℕ` such that both
`j ↦ U (φ j)` and `j ↦ D (φ j)` are injective, and both
  `∑' j, ENNReal.ofReal (((jac (U (φ j))) ^ 2)⁻¹) ≠ ⊤` and
  `∑' j, ENNReal.ofReal (((jac (D (φ j))) ^ 2)⁻¹) ≠ ⊤`. -/
public theorem hidden_hasFixedScalePeer_injective_subseq_jac_and_satellite_summable
    {c : ℂ} (hh : c ∈ Periods.hidden) (hpeer : HasFixedScalePeer c) :
    ∃ (U D : ℕ → ↑components) (r : ℕ → ℝ) (φ : ℕ → ℕ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      (0 < Metric.infDist c Mᶜ ∧ ∀ j, Metric.infDist c Mᶜ ≤ dist c (central (U (φ j))).val) ∧
      StrictMono φ ∧
      Function.Injective (fun j => U (φ j)) ∧
      Function.Injective (fun j => D (φ j)) ∧
      (∀ j, period (D (φ j)) = 2 * period (U (φ j))) ∧
      (∑' j : ℕ, ENNReal.ofReal (((jac (U (φ j))) ^ 2)⁻¹)) ≠ ⊤ ∧
      (∑' j : ℕ, ENNReal.ofReal (((jac (D (φ j))) ^ 2)⁻¹)) ≠ ⊤ := by
  obtain ⟨U, D, r, hwin, hrjac, hjac, hper, hr0, _, _, _, hD⟩ :=
    hasFixedScalePeer_perturb_limit_and_period_atTop hpeer
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hD
  -- Build strictly increasing φ with strictly increasing period (U (φ j))
  have hstep : ∀ N : ℕ, ∃ k : ℕ, N < k ∧ K₀ ≤ k ∧ period (U N) < period (U k) := by
    intro N
    have hgt : ∀ᶠ k in atTop, period (U N) < period (U k) :=
      hper.eventually (Filter.eventually_gt_atTop (period (U N)))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hgt
    let k := max (max (N + 1) K₀) M
    exact ⟨k, by omega, by omega, hM k (le_max_right _ _)⟩
  let φ : ℕ → ℕ := Nat.rec K₀ (fun _ prev => Classical.choose (hstep prev))
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun j => (Classical.choose_spec (hstep (φ j))).1
  have hφ_ge : ∀ j, K₀ ≤ φ j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j => exact (Classical.choose_spec (hstep (φ j))).2.1
  have hper_strict : StrictMono (fun j => period (U (φ j))) :=
    strictMono_nat_of_lt_succ fun j => (Classical.choose_spec (hstep (φ j))).2.2
  have hU_inj : Function.Injective (fun j => U (φ j)) := by
    intro a b hab
    have hpeq : period (U (φ a)) = period (U (φ b)) := congrArg period hab
    exact hper_strict.injective hpeq
  have hD_per : ∀ j, period (D (φ j)) = 2 * period (U (φ j)) :=
    fun j => (hK₀ (φ j) (hφ_ge j)).1
  have hD_inj : Function.Injective (fun j => D (φ j)) := by
    intro a b hab
    have hpeq : period (D (φ a)) = period (D (φ b)) := congrArg period hab
    rw [hD_per a, hD_per b] at hpeq
    exact hper_strict.injective (by omega)
  have htsum_all : (∑' W : ↑components, ENNReal.ofReal (((jac W) ^ 2)⁻¹)) ≠ ⊤ := by
    have hlt : (∑' W : ↑components, ENNReal.ofReal (((jac W) ^ 2)⁻¹)) < ⊤ :=
      calc ∑' W : ↑components, ENNReal.ofReal (((jac W) ^ 2)⁻¹)
          ≤ ∑' W : ↑components, ENNReal.ofReal (Real.pi⁻¹) * volume W.val := by
              refine ENNReal.tsum_le_tsum fun W => ?_
              have hjac := jac_pos W
              have hce := (center_estimate W).2
              have h1 : ((jac W) ^ 2)⁻¹ ≤ Real.pi⁻¹ * volume.real W.val := by
                rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div,
                  div_le_div_iff₀ (sq_pos_of_pos hjac) Real.pi_pos, one_mul]
                linarith
              calc ENNReal.ofReal (((jac W) ^ 2)⁻¹)
                  ≤ ENNReal.ofReal (Real.pi⁻¹ * volume.real W.val) := ENNReal.ofReal_le_ofReal h1
                _ = ENNReal.ofReal (Real.pi⁻¹) * ENNReal.ofReal (volume.real W.val) :=
                    ENNReal.ofReal_mul (by positivity)
                _ = ENNReal.ofReal (Real.pi⁻¹) * volume W.val := by
                    have hfin : volume W.val ≠ ⊤ :=
                      measure_ne_top_of_subset (component_sub W) Interior.finite_M
                    rw [measureReal_def, ENNReal.ofReal_toReal hfin]
        _ = ENNReal.ofReal (Real.pi⁻¹) * ∑' W : ↑components, volume W.val := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (Real.pi⁻¹) * volume attracting := by rw [component_sum]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_attracting_lt_top'''
    exact hlt.ne
  have hsum_inj : ∀ f : ℕ → ↑components, Function.Injective f →
      (∑' j : ℕ, ENNReal.ofReal (((jac (f j)) ^ 2)⁻¹)) ≠ ⊤ := fun f hf =>
    ne_top_of_le_ne_top htsum_all
      (ENNReal.tsum_comp_le_tsum_of_injective hf fun W => ENNReal.ofReal (((jac W) ^ 2)⁻¹))
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  exact ⟨U, D, r, φ, hwin, ⟨hmax.1, fun j => hmax.2.2.2 (U (φ j))⟩, hφ_strict, hU_inj, hD_inj, hD_per,
    hsum_inj _ hU_inj, hsum_inj _ hD_inj⟩

end MandelbrotArea.QuadTransferKoebeLogFreeShellBudgetBridge
