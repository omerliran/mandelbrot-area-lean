module

public import MandelbrotArea.QuadTransferKoebeHiddenCauchyPrefixBridge
public import MandelbrotArea.QuadTransferParameterDiskZeroBridge
public import MandelbrotArea.QuadTransferWeightExplosion
public import MandelbrotArea.QuadTransferBarrierWeightInverseMassBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 141: Pointwise Zero-Free Derivative Squeeze, Next-Step Transversality Lock, Pointwise Weight-Explosion / Lyapunov Density Lock on `Periods.hidden`, and Macroscopic-Window Core-Escape Barrier-Total Lock on Cell 1

Building directly on Pass 140 (`QuadTransferKoebeHiddenCauchyPrefixBridge.lean`):

1. **Original Theorem 1 (`hidden_zero_free_deriv_squeeze_and_succ_transversality`):**
   Pointwise on EVERY `c ∈ Periods.hidden` (Cells 4 & 5, `R₀ := Metric.infDist c Mᶜ > 0`,
   no `InfiniteReturns`, no `ThickAt`):
   - `∀ q : ℕ, ‖deriv (critical q) c‖ ^ 2 ≤ (128 / R₀ ^ 2) * ‖critical q c‖`,
   - `∀ q : ℕ, ‖dyn c q‖ ^ 2 * ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 ≤ (128 / R₀ ^ 2) * ‖critical q c‖`,
   - `∀ q : ℕ, ‖critical q c‖ ≤ R₀ / 8 → 1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧ 1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖`,
   - along every return sequence `critical (n k) c → 0`, `deriv (critical (n k)) c → 0` and
     `deriv (critical (n k + 1)) c → 1`.

2. **Original Theorem 2 (`hidden_pointwise_weight_explosion_and_lyapunov_density_lock`):**
   Lifts Pass 140's pointwise `Subexponential c` across ALL of `Periods.hidden` (zero
   measure-theory loss) into `QuadTransferWeightExplosion` and `QuadTransferLyapunovNull`:
   - pointwise `EnergyExplosion` vs `DeepBoundedScale` count gap `< α * N`,
   - pointwise zero-Lyapunov (`SubexponentialDyn c`) `GoodScale` density `0` and complement density `1`,
   - pointwise bounded-`dyn` `GoodScale` `o(N / log N)` bound and eventual `DeepBoundedScale → EnergyExplosion`,
   - pointwise summable-inverse-`dyn` `DeepBoundedScale` upper density `< α`.

3. **Original Theorem 3 (`macroscopicWindowPeer_sublevel_core_escape_and_barrier_total_lock`):**
   Pointwise on EVERY `c ∉ attracting` with `MacroscopicWindowPeer c` (all of Cell 1 —
   both `StrictInterior` and `BoundaryHugging`, no `ThickAt`):
   fuses Pass 139's logarithmic-core `Sublevel.piece` containment, Pass 140's `4 * r k`
   barrier escape & sphere crossing, and Pass 51's `barrier_total_ge_weighted_sum` into a
   simultaneous `2 * √(r k)`-scaled `Surgery.Barrier.total c i B` lower bound.

4. **Original Theorem 4 (`volume_infiniteReturns_eq_zero_iff_fivefold_hidden_squeeze_cells`):**
   Upgrades Pass 140's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   by equipping Cells 4 & 5 on `Periods.hidden` pointwise with the quadratic derivative squeeze
   and immediate next-step transversality lock.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenSqueezeWeightBridge

noncomputable section

open scoped Topology Real ENNReal Classical
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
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
open MandelbrotArea.QuadTransferKoebeHiddenCauchyPrefixBridge

/-- Original Theorem 1 (Cells 4 & 5 — Pointwise Zero-Free Quadratic Derivative Squeeze,
Signed-Prefix Squeeze, Immediate Next-Step Transversality Lock, and Return-Limit Law on
`Periods.hidden`):
Uses `exists_center_in_ball_of_deriv_distortion` and Cauchy's second-derivative bound on
`closedBall c (R₀ / 2)` together with Pass 140's `‖deriv (critical q) c‖ ≤ 2 / R₀` and
`param_succ`. -/
public theorem hidden_zero_free_deriv_squeeze_and_succ_transversality
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    (∀ q : ℕ,
      ‖deriv (critical q) c‖ ^ 2 ≤ (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
    (∀ q : ℕ,
      ‖dyn c q‖ ^ 2 * ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 ≤
        (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
    (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
      1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
      1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
    (∀ n : ℕ → ℕ, Tendsto (fun k => critical (n k) c) atTop (𝓝 0) →
      Tendsto (fun k => deriv (critical (n k)) c) atTop (𝓝 0) ∧
      Tendsto (fun k => deriv (critical (n k + 1)) c) atTop (𝓝 1)) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hcauchy := hidden_uniform_cauchy_all_orders_and_subexponential hh
  have hpref := hidden_signed_prefix_universal_bound_and_zero_sum_lock hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  set R₀ := Metric.infDist c Mᶜ
  have hderiv_bd : ∀ q : ℕ, ‖deriv (critical q) c‖ ≤ 2 / R₀ := hcauchy.2.1
  have hnz : ∀ q : ℕ, dyn c q ≠ 0 := hpref.1
  have hd2_bd : ∀ (q : ℕ) (w : ℂ), w ∈ closedBall c (R₀ / 2) →
      ‖deriv (deriv (critical q)) w‖ ≤ 16 / R₀ ^ 2 := by
    intro q w hw
    have hw_dist : dist w c ≤ R₀ / 2 := Metric.mem_closedBall.mp hw
    have hball_sub : ∀ r : ℝ, r < R₀ / 2 → sphere w r ⊆ ball c R₀ := by
      intro r hr z hz
      rw [Metric.mem_ball]
      have hzw : dist z w = r := Metric.mem_sphere.mp hz
      calc dist z c ≤ dist z w + dist w c := dist_triangle z w c
        _ = r + dist w c := by rw [hzw]
        _ < R₀ / 2 + R₀ / 2 := by linarith
        _ = R₀ := by ring
    have hc2_r : ∀ r : ℝ, 0 < r → r < R₀ / 2 →
        ‖iteratedDeriv 2 (critical q) w‖ ≤ (Nat.factorial 2 : ℝ) * 2 / r ^ 2 := by
      intro r hr0 hrR
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
        (c := w) (R := r) (C := 2) 2 hr0 (critical_entire q).diffContOnCl
        (fun z hz => (hmax.2.2.1 z (hball_sub r hrR hz) q).2)
    have hcont : ContinuousAt (fun r : ℝ => (Nat.factorial 2 : ℝ) * 2 / r ^ 2) (R₀ / 2) :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (by positivity))
    have htend : Tendsto (fun r : ℝ => (Nat.factorial 2 : ℝ) * 2 / r ^ 2) (𝓝[<] (R₀ / 2))
        (𝓝 ((Nat.factorial 2 : ℝ) * 2 / (R₀ / 2) ^ 2)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[<] (R₀ / 2),
        ‖iteratedDeriv 2 (critical q) w‖ ≤ (Nat.factorial 2 : ℝ) * 2 / r ^ 2 := by
      filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < R₀ / 2)] with r ⟨hr0, hrR⟩
      exact hc2_r r hr0 hrR
    have hlim := ge_of_tendsto htend hev
    have heq2 : iteratedDeriv 2 (critical q) w = deriv (deriv (critical q)) w := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq2] at hlim
    have hval : (Nat.factorial 2 : ℝ) * 2 / (R₀ / 2) ^ 2 = 16 / R₀ ^ 2 := by
      norm_num [Nat.factorial]
      field_simp [hR₀.ne']
      ring
    linarith
  have hsqueeze : ∀ q : ℕ, ‖deriv (critical q) c‖ ^ 2 ≤ (128 / R₀ ^ 2) * ‖critical q c‖ := by
    intro q
    by_cases h0 : deriv (critical q) c = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero]
      positivity
    · have hd_pos : 0 < ‖deriv (critical q) c‖ := norm_pos_iff.mpr h0
      set R : ℝ := (R₀ ^ 2 / 32) * ‖deriv (critical q) c‖
      have hR_pos : 0 < R := by positivity
      have hR_le_half : R ≤ R₀ / 2 := by
        have h1 : R ≤ (R₀ ^ 2 / 32) * (2 / R₀) :=
          mul_le_mul_of_nonneg_left (hderiv_bd q) (by positivity)
        have h2 : (R₀ ^ 2 / 32) * (2 / R₀) = R₀ / 16 := by
          field_simp [hR₀.ne']
          ring
        linarith
      have hR_le_R₀ : R ≤ R₀ := by linarith
      have hdf_entire : Differentiable ℂ (deriv (critical q)) :=
        differentiableOn_univ.mp
          (((critical_entire q).differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn)
      have hdist : ∀ w ∈ closedBall c R,
          ‖deriv (critical q) w - deriv (critical q) c‖ ≤ (1 / 2) * ‖deriv (critical q) c‖ := by
        intro w hw
        have hmvt : ‖deriv (critical q) w - deriv (critical q) c‖ ≤ (16 / R₀ ^ 2) * ‖w - c‖ := by
          refine (convex_closedBall c R).norm_image_sub_le_of_norm_deriv_le
            (fun z _ => hdf_entire z) (fun z hz => ?_) (mem_closedBall_self hR_pos.le) hw
          exact hd2_bd q z (Metric.closedBall_subset_closedBall hR_le_half hz)
        have hwc : ‖w - c‖ ≤ R := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
        have hstep : (16 / R₀ ^ 2) * ‖w - c‖ ≤ (16 / R₀ ^ 2) * R :=
          mul_le_mul_of_nonneg_left hwc (by positivity)
        have hEq : (16 / R₀ ^ 2) * R = (1 / 2) * ‖deriv (critical q) c‖ := by
          dsimp [R]
          field_simp [hR₀.ne']
          ring
        linarith
      have hnot_lt : ¬(‖critical q c‖ < (1 / 4) * ‖deriv (critical q) c‖ * R) := by
        intro hlt
        obtain ⟨a, ha_ball, ha_zero⟩ :=
          exists_center_in_ball_of_deriv_distortion hR_pos hlt hdist
        exact (hmax.2.2.1 a (Metric.ball_subset_ball hR_le_R₀ ha_ball) q).1 ha_zero
      push Not at hnot_lt
      have hEq : (1 / 4) * ‖deriv (critical q) c‖ * R =
          (R₀ ^ 2 / 128) * ‖deriv (critical q) c‖ ^ 2 := by
        dsimp [R]
        ring
      rw [hEq] at hnot_lt
      have hR₀2 : 0 < R₀ ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hnot_lt (show 0 ≤ 128 / R₀ ^ 2 by positivity)
      have hsimp : (128 / R₀ ^ 2) * ((R₀ ^ 2 / 128) * ‖deriv (critical q) c‖ ^ 2) =
          ‖deriv (critical q) c‖ ^ 2 := by
        field_simp [hR₀.ne']
      linarith
  have hpref_sq : ∀ q : ℕ,
      ‖dyn c q‖ ^ 2 * ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 ≤
        (128 / R₀ ^ 2) * ‖critical q c‖ := by
    intro q
    have hprod_eq : ‖dyn c q‖ * ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ =
        ‖deriv (critical q) c‖ := by
      rw [← derivative_ratio hnz q, norm_div]
      have hd_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr (hnz q)
      rw [mul_div_cancel₀ _ hd_pos.ne']
    calc ‖dyn c q‖ ^ 2 * ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2
        = (‖dyn c q‖ * ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖) ^ 2 := by ring
      _ = ‖deriv (critical q) c‖ ^ 2 := by rw [hprod_eq]
      _ ≤ (128 / R₀ ^ 2) * ‖critical q c‖ := hsqueeze q
  have hsucc : ∀ q : ℕ, ‖critical q c‖ ≤ R₀ / 8 →
      1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
      1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖ := by
    intro q hq
    have hps := param_succ c q
    have hterm : ‖2 * critical q c * deriv (critical q) c‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      calc (2 : ℝ) * ‖critical q c‖ * ‖deriv (critical q) c‖
          ≤ 2 * (R₀ / 8) * (2 / R₀) := by
            gcongr
            exact hderiv_bd q
        _ = 1 / 2 := by field_simp [hR₀.ne']; ring
    have h1 : 1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖2 * critical q c * deriv (critical q) c‖ ≤
          ‖(1 : ℂ) + 2 * critical q c * deriv (critical q) c‖ := by
        simpa [sub_neg_eq_add] using
          norm_sub_norm_le (1 : ℂ) (-(2 * critical q c * deriv (critical q) c))
      rw [norm_one, add_comm, ← hps] at htri
      linarith
    have hprod_eq : ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖ =
        ‖deriv (critical (q + 1)) c‖ := by
      rw [← derivative_ratio hnz (q + 1), norm_div]
      have hd_pos : 0 < ‖dyn c (q + 1)‖ := norm_pos_iff.mpr (hnz (q + 1))
      rw [mul_div_cancel₀ _ hd_pos.ne']
    exact ⟨h1, by rwa [hprod_eq]⟩
  have hlim : ∀ n : ℕ → ℕ, Tendsto (fun k => critical (n k) c) atTop (𝓝 0) →
      Tendsto (fun k => deriv (critical (n k)) c) atTop (𝓝 0) ∧
      Tendsto (fun k => deriv (critical (n k + 1)) c) atTop (𝓝 1) := by
    intro n hcrit0
    have hnorm0 : Tendsto (fun k => ‖critical (n k) c‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hcrit0
    have hsq0 : Tendsto (fun k => ‖deriv (critical (n k)) c‖ ^ 2) atTop (𝓝 0) := by
      have hlim_rhs : Tendsto (fun k => (128 / R₀ ^ 2) * ‖critical (n k) c‖) atTop (𝓝 0) := by
        simpa using hnorm0.const_mul (128 / R₀ ^ 2)
      exact squeeze_zero (fun k => sq_nonneg _) (fun k => hsqueeze (n k)) hlim_rhs
    have hd_norm0 : Tendsto (fun k => ‖deriv (critical (n k)) c‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      simp only [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k => Real.sqrt_sq (norm_nonneg _)
    have hd0 : Tendsto (fun k => deriv (critical (n k)) c) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hd_norm0
    have hd1 : Tendsto (fun k => deriv (critical (n k + 1)) c) atTop (𝓝 1) := by
      have hcomb : Tendsto (fun k => 2 * critical (n k) c * deriv (critical (n k)) c + 1)
          atTop (𝓝 (2 * 0 * 0 + 1)) :=
        ((tendsto_const_nhds.mul hcrit0).mul hd0).add tendsto_const_nhds
      simp only [mul_zero, zero_add] at hcomb
      exact hcomb.congr fun k => (param_succ c (n k)).symm
    exact ⟨hd0, hd1⟩
  exact ⟨hsqueeze, hpref_sq, hsucc, hlim⟩

/-- Original Theorem 2 (Cells 4 & 5 — Pointwise Weight-Explosion, Zero-Lyapunov `GoodScale`
Nullity, Bounded-`dyn` Eventual `EnergyExplosion`, and Summable-Inverse-`dyn` Density Cap
across ALL of `Periods.hidden`):
Eliminates all `ThickAt` / measure-theoretic hypotheses by feeding Pass 140's pointwise
`Subexponential c` directly into `QuadTransferWeightExplosion` and `QuadTransferLyapunovNull`. -/
public theorem hidden_pointwise_weight_explosion_and_lyapunov_density_lock :
    (∀ {K α : ℝ}, 1024 ≤ K → 0 < α →
      ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
        ∀ {c : ℂ}, c ∈ Periods.hidden →
          ∀ᶠ (N : ℕ) in atTop,
            ((((Finset.Icc 1 N).filter (fun n => DeepBoundedScale c K L n)).card : ℝ) -
             (((Finset.Icc 1 N).filter (fun n => EnergyExplosion c K L C n)).card : ℝ)) <
              α * (N : ℝ)) ∧
    (∀ {K : ℝ}, 1 ≤ K →
      ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
        ∀ {c : ℂ}, c ∈ Periods.hidden → SubexponentialDyn c →
          Tendsto
            (fun N : ℕ =>
              (((Finset.Icc 1 N).filter (fun n => GoodScale c K L C n)).card : ℝ) / (N : ℝ))
            atTop (𝓝 0) ∧
          Tendsto
            (fun N : ℕ =>
              (((Finset.Icc 1 N).filter (fun n => ¬ GoodScale c K L C n)).card : ℝ) / (N : ℝ))
            atTop (𝓝 1)) ∧
    (∀ {K : ℝ}, 1024 ≤ K →
      ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
        ∀ {c : ℂ}, c ∈ Periods.hidden → ∀ {B : ℝ}, (∀ n : ℕ, ‖dyn c n‖ ≤ B) →
          Tendsto
            (fun N : ℕ =>
              let m : ℝ := (((Finset.Icc 1 N).filter (fun n => GoodScale c K L C n)).card : ℝ)
              m * Real.log m / (N : ℝ))
            atTop (𝓝 0) ∧
          ∀ {C' : ℝ}, 2 * K < C' →
            ∀ᶠ (n : ℕ) in atTop, DeepBoundedScale c K L n → EnergyExplosion c K L C' n) ∧
    (∀ {K α S : ℝ}, 1024 ≤ K → 0 < α → 0 ≤ S →
      ∃ L₀ : ℝ, 6000 ≤ L₀ ∧
        ∀ {c : ℂ}, c ∈ Periods.hidden →
          (∀ n : ℕ, ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ S) →
          ∀ᶠ (N : ℕ) in atTop,
            (((Finset.Icc 1 N).filter (fun n => DeepBoundedScale c K L₀ n)).card : ℝ) <
              α * (N : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K α hK hα
    obtain ⟨L, C, hL, hC, hgap⟩ := energyExplosion_count_gap_eventually_lt hK hα
    refine ⟨L, C, hL, hC, fun {c} hh => ?_⟩
    have hcM : c ∈ M := interior_subset hh.1
    have hna : c ∉ attracting := fun hA => hh.2 (subset_closure hA)
    have hsub : Subexponential c :=
      (hidden_uniform_cauchy_all_orders_and_subexponential hh).2.2.2
    exact hgap hcM hna hsub
  · intro K hK
    obtain ⟨L, C, hL, hC, hzero⟩ := goodScale_density_zero_of_subexponential_dyn hK
    refine ⟨L, C, hL, hC, fun {c} hh hsubdyn => ?_⟩
    have hcM : c ∈ M := interior_subset hh.1
    have hsub : Subexponential c :=
      (hidden_uniform_cauchy_all_orders_and_subexponential hh).2.2.2
    have h0 := hzero hcM hsub hsubdyn
    have h1 : Tendsto
        (fun N : ℕ =>
          1 - (((Finset.Icc 1 N).filter (fun n => GoodScale c K L C n)).card : ℝ) / (N : ℝ))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    refine ⟨h0, h1.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpart : ((Finset.Icc 1 N).filter (fun n => GoodScale c K L C n)).card +
        ((Finset.Icc 1 N).filter (fun n => ¬ GoodScale c K L C n)).card = N := by
      rw [Finset.card_filter_add_card_filter_not]
      simp
    have hpart_r :
        (((Finset.Icc 1 N).filter (fun n => GoodScale c K L C n)).card : ℝ) +
        (((Finset.Icc 1 N).filter (fun n => ¬ GoodScale c K L C n)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hpart
    field_simp [hN_pos.ne']
    linarith
  · intro K hK
    obtain ⟨L, C, hL, hC, hbd_log⟩ :=
      goodScale_count_mul_log_tendsto_zero_of_bounded_dyn (by linarith : 1 ≤ K)
    refine ⟨L, C, hL, hC, fun {c} hh {B} hB => ?_⟩
    have hcM : c ∈ M := interior_subset hh.1
    have hna : c ∉ attracting := fun hA => hh.2 (subset_closure hA)
    have hsub : Subexponential c :=
      (hidden_uniform_cauchy_all_orders_and_subexponential hh).2.2.2
    have hB1 : ∀ n : ℕ, ‖dyn c n‖ ≤ max 1 B := fun n => (hB n).trans (le_max_right 1 B)
    refine ⟨hbd_log hcM hsub (le_max_left 1 B) hB1, fun {C'} hC' => ?_⟩
    exact eventually_energyExplosion_of_bounded_dyn hcM hna hK (by linarith : (1000 : ℝ) ≤ L) hC' hB
  · intro K α S hK hα hS
    obtain ⟨L₀, hL₀, hcap⟩ := deepBoundedScale_count_eventually_lt_of_summable hK hα hS
    refine ⟨L₀, hL₀, fun {c} hh hsum => ?_⟩
    have hcM : c ∈ M := interior_subset hh.1
    have hna : c ∉ attracting := fun hA => hh.2 (subset_closure hA)
    have hsub : Subexponential c :=
      (hidden_uniform_cauchy_all_orders_and_subexponential hh).2.2.2
    exact hcap hcM hna hsub hsum

/-- Original Theorem 3 (Cell 1 — Simultaneous Logarithmic-Core `Sublevel.piece` Containment,
`4 * r k` Barrier Escape & Sphere Crossing, and `2 * √(r k)`-Scaled `Surgery.Barrier.total`
Lower Bound on `MacroscopicWindowPeer`, without `ThickAt`):
Fuses Pass 139 (`macroscopicWindowPeer_cubic_harnack_and_sublevel_core`), Pass 140
(`macroscopicWindowPeer_barrier_escape_and_sphere_crossing`), and Pass 51
(`barrier_total_ge_weighted_sum`). -/
public theorem macroscopicWindowPeer_sublevel_core_escape_and_barrier_total_lock
    {c : ℂ} (hna : c ∉ attracting) (hmac : MacroscopicWindowPeer c) :
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      ∃ᶠ k in atTop,
        0 < r k ∧
        ∀ (i : ℕ), 0 < i → 2 * 10 ^ 24 * i ≤ period (U k) - 1 →
          ∀ {A : ℝ}, 1 < A → Real.exp 1 * ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ≤ A →
            ∀ {B : ℝ}, Real.exp 1 * ‖dyn c i‖ < B →
              ball c ((2 * r k) / (1 + 2 * Real.log A)) ⊆ Sublevel.piece c i B ∧
              (Surgery.Barrier.roots c i B).Nonempty ∧
              (∀ V ∈ Surgery.Barrier.roots c i B, 4 * r k ≤ dist c (central V).val) ∧
              ¬(Sublevel.piece c i B ⊆ ball c (4 * r k)) ∧
              (∀ ρ ∈ Ioo (0 : ℝ) (4 * r k),
                ∃ w ∈ sphere c ρ, w ∈ Sublevel.piece c i B ∧ ‖dyn w i‖ < B) ∧
              2 * Real.sqrt (r k) *
                ∑ V ∈ Surgery.Barrier.roots c i B,
                  Real.sqrt (jac V) *
                    (((i / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c i B V)) ≤
                Surgery.Barrier.total c i B := by
  obtain ⟨U, r, hwin, hr0, hper, hfreq⟩ := hmac
  have hper2 : ∀ᶠ k in atTop, 2 ≤ period (U k) := hper.eventually (eventually_ge_atTop 2)
  refine ⟨U, r, hr0, hper, ((hfreq.and_eventually hwin).and_eventually hper2).mono ?_⟩
  rintro k ⟨⟨⟨hrpos, hdist⟩, hwk⟩, hp2⟩
  have hcl : Schottky.clear c (4 * r k) (period (U k) - 1) := by
    intro t ht j hj
    have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
      rw [Metric.mem_ball] at ht ⊢
      have htri := dist_triangle t c (central (U k)).val
      linarith
    exact hwk.free t ht_in j hj
  refine ⟨hrpos, fun i hi_pos hi_small A hA hfc B hB => ?_⟩
  have hi_le : i ≤ period (U k) - 1 := by omega
  have hpm1_pos : (0 : ℝ) < ((period (U k) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < period (U k) - 1 by omega)
  have hfrac_le1 : 2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hpm1_pos]
    exact_mod_cast hi_small
  have hexp_le : Real.exp (2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ)) ≤
      Real.exp 1 := Real.exp_le_exp.mpr hfrac_le1
  have hlow_e : ∀ x ∈ ball c (2 * r k),
      1 ≤ (Real.exp 1 * ((i : ℝ) + 1) ^ 3) * ‖dyn x i‖ := by
    intro x hx
    have hdx : dist c x < 2 * r k := by rw [Metric.mem_ball, dist_comm] at hx; exact hx
    have hdx4 : dist c x < 4 * r k := by linarith
    have hstep : 1 ≤ Real.exp (2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ)) *
        (((i : ℝ) + 1) ^ 3 * ‖dyn x i‖) := by
      refine Surgery.Margin.lower hna hcl hdx4 hi_le (by positivity) ?_
      have hcancel : (2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ)) *
          ((period (U k) - 1 : ℕ) : ℝ) = 2 * 10 ^ 24 * (i : ℝ) :=
        div_mul_cancel₀ _ hpm1_pos.ne'
      rw [hcancel]
      nlinarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i]
    have hv_nn : 0 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn x i‖ := by positivity
    calc (1 : ℝ)
        ≤ Real.exp (2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ)) *
            (((i : ℝ) + 1) ^ 3 * ‖dyn x i‖) := hstep
      _ ≤ Real.exp 1 * (((i : ℝ) + 1) ^ 3 * ‖dyn x i‖) :=
          mul_le_mul_of_nonneg_right hexp_le hv_nn
      _ = (Real.exp 1 * ((i : ℝ) + 1) ^ 3) * ‖dyn x i‖ := by ring
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hden_gt : 1 < 1 + 2 * Real.log A := by linarith
  have hden_pos : 0 < 1 + 2 * Real.log A := by linarith
  set ρ₀ : ℝ := (2 * r k) / (1 + 2 * Real.log A)
  have hρ₀_pos : 0 < ρ₀ := div_pos (by positivity) hden_pos
  have hρ₀_lt : ρ₀ < 2 * r k := div_lt_self (by positivity) hden_gt
  have hcore : ball c ρ₀ ⊆ Sublevel.piece c i B := by
    have hbd : ∀ z ∈ ball c ρ₀, ‖dyn z i‖ ≤ Real.exp 1 * ‖dyn c i‖ := by
      intro z hz
      have hz_big : z ∈ ball c (2 * r k) := Metric.ball_subset_ball hρ₀_lt.le hz
      have hdz : dist c z < ρ₀ := by rwa [Metric.mem_ball, dist_comm] at hz
      have hcond : 2 * Real.log A * dist c z ≤ 2 * r k - dist c z := by
        have h1 := (lt_div_iff₀ hden_pos).mp hdz
        linarith
      exact Visits.compare_modulus (by positivity : 0 < 2 * r k)
        (by positivity : 0 < Real.exp 1 * ((i : ℝ) + 1) ^ 3) hA
        (fun x _ => dyn_analytic x i) hlow_e hfc hz_big hcond
    have hball_sub : ball c ρ₀ ⊆ {x : ℂ | ‖dyn x i‖ < B} := fun z hz =>
      (hbd z hz).trans_lt hB
    exact (convex_ball c ρ₀).isPreconnected.subset_connectedComponentIn (mem_ball_self hρ₀_pos) hball_sub
  have hdyn_lt_B : ‖dyn c i‖ < B := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hnn : 0 ≤ ‖dyn c i‖ := norm_nonneg _
    nlinarith
  have hrad := Surgery.Barrier.radial hna hi_pos hdyn_lt_B
  have hne : (Surgery.Barrier.roots c i B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.prod_empty, one_mul] at hrad
    linarith
  have hfar : ∀ V ∈ Surgery.Barrier.roots c i B, 4 * r k ≤ dist c (central V).val := by
    intro V hV
    have hperV : period V ≤ i := (Surgery.Barrier.mem_roots.mp hV).1
    exact Surgery.Threshold.away hcl (hperV.trans hi_le)
  have hno_sub : ¬(Sublevel.piece c i B ⊆ ball c (4 * r k)) := by
    intro hsub
    obtain ⟨V, hV⟩ := hne
    have hVpiece : (central V).val ∈ Sublevel.piece c i B :=
      (Surgery.Barrier.mem_roots.mp hV).2
    have hVball : (central V).val ∈ ball c (4 * r k) := hsub hVpiece
    rw [Metric.mem_ball, dist_comm] at hVball
    linarith [hfar V hV]
  have hcross : ∀ ρ ∈ Ioo (0 : ℝ) (4 * r k),
      ∃ w ∈ sphere c ρ, w ∈ Sublevel.piece c i B ∧ ‖dyn w i‖ < B := by
    intro ρ ⟨hρ0, hρ4⟩
    obtain ⟨V, hV⟩ := hne
    have hVmem : (central V).val ∈ Sublevel.piece c i B :=
      (Surgery.Barrier.mem_roots.mp hV).2
    have hVdist : 4 * r k ≤ dist c (central V).val := hfar V hV
    have hcmem : c ∈ Sublevel.piece c i B := Sublevel.piece_mem hdyn_lt_B
    have hpre : IsPreconnected (Sublevel.piece c i B) := isPreconnected_connectedComponentIn
    have hcont : ContinuousOn (fun w : ℂ => dist c w) (Sublevel.piece c i B) :=
      (continuous_const.dist continuous_id).continuousOn
    have hρ_in : ρ ∈ Icc (dist c c) (dist c (central V).val) := by
      rw [dist_self]
      exact ⟨hρ0.le, hρ4.le.trans hVdist⟩
    obtain ⟨w, hw_piece, hw_eq⟩ := hpre.intermediate_value hcmem hVmem hcont hρ_in
    refine ⟨w, ?_, hw_piece, Sublevel.piece_lt hw_piece⟩
    rwa [Metric.mem_sphere, dist_comm]
  have htot :
      2 * Real.sqrt (r k) *
        ∑ V ∈ Surgery.Barrier.roots c i B,
          Real.sqrt (jac V) *
            (((i / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c i B V)) ≤
        Surgery.Barrier.total c i B := by
    have hbase :=
      barrier_total_ge_weighted_sum (c := c) (n := i) (B := B) hna
    have hstep :
        2 * Real.sqrt (r k) *
          ∑ V ∈ Surgery.Barrier.roots c i B,
            Real.sqrt (jac V) *
              (((i / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c i B V)) ≤
        ∑ V ∈ Surgery.Barrier.roots c i B,
          Real.sqrt (dist c (central V).val * jac V) *
            (((i / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c i B V)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun V hV => ?_
      have hVfar : 4 * r k ≤ dist c (central V).val := hfar V hV
      have hjac_nn : 0 ≤ jac V := (jac_pos V).le
      have hsqrt_le : 2 * Real.sqrt (r k) * Real.sqrt (jac V) ≤
          Real.sqrt (dist c (central V).val * jac V) := by
        have h4 : 2 * Real.sqrt (r k) = Real.sqrt (4 * r k) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h4, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * r k)]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hVfar hjac_nn)
      have hfac_nn : 0 ≤ ((i / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c i B V) := by
        positivity
      calc 2 * Real.sqrt (r k) *
            (Real.sqrt (jac V) *
              (((i / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c i B V)))
          = (2 * Real.sqrt (r k) * Real.sqrt (jac V)) *
              (((i / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c i B V)) := by ring
        _ ≤ Real.sqrt (dist c (central V).val * jac V) *
              (((i / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c i B V)) :=
            mul_le_mul_of_nonneg_right hsqrt_le hfac_nn
    exact hstep.trans hbase
  exact ⟨hcore, hne, hfar, hno_sub, hcross, htot⟩

/-- Original Theorem 4 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):
Equips Cells 4 & 5 on `Periods.hidden` pointwise with the quadratic derivative squeeze
`‖deriv (critical q) c‖ ^ 2 ≤ (128 / R₀ ^ 2) * ‖critical q c‖` and the immediate next-step
transversality lock `‖critical q c‖ ≤ R₀ / 8 → 1 / 2 ≤ ‖deriv (critical (q + 1)) c‖`. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_hidden_squeeze_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖)} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_cauchy_prefix_cells]
  have hcell4 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum⟩
      have hsq := hidden_zero_free_deriv_squeeze_and_succ_transversality hh
      exact ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum,
        hsq.1, hsq.2.2.1⟩
    · rintro ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, _, _⟩
      exact ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum⟩
  have hcell5 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum⟩
      have hsq := hidden_zero_free_deriv_squeeze_and_succ_transversality hh
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum,
        hsq.1, hsq.2.2.1⟩
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, _, _⟩
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum⟩
  rw [hcell4, hcell5]

end

end MandelbrotArea.QuadTransferKoebeHiddenSqueezeWeightBridge
