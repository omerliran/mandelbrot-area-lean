module

public import MandelbrotArea.QuadTransferKoebeMultiScalePerturbBridge
public import MandelbrotArea.QuadTransferHiddenMaximalDiskHarnackBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 133: Pointwise Elimination of Macroscopic Windows on `Periods.hidden`, Microscopic/Macroscopic Peer Split, and Multi-Scale `tsum` Shell Decay

Building on Pass 132 (`QuadTransferKoebeMultiScalePerturbBridge.lean`) and Pass 123
(`QuadTransferHiddenMaximalDiskHarnackBridge.lean`):

1. **Original Theorem 1 (`hidden_not_macroscopicWindowPeer_and_microscopic_collapse`):**
   On EVERY `c ∈ Periods.hidden`, `¬MacroscopicWindowPeer c` holds pointwise unconditionally
   (for ALL sequences `U, r` with `r k → 0`), and every `HasFixedScalePeer c` on `Periods.hidden`
   automatically satisfies `MicroscopicWindowPeer c` with `r k / dist c (central (U k)) → 0` and
   eventual disjointness of `ball (central (U k)) (8 * r k)` from `ball c (infDist c Mᶜ / 2)`.

2. **Original Theorem 2 (`hasFixedScalePeer_macroscopic_microscopic_dichotomy`):**
   Every `HasFixedScalePeer c` unconditionally satisfies `MacroscopicWindowPeer c ∨ MicroscopicWindowPeer c`,
   and at every `c ∈ exceptional` with `ThickAt exceptional c`, the `MacroscopicWindowPeer`
   branch carries the full `Surgery.Threshold.lower` + `CubicLocation.no_either` uniform derivative
   and `DeepPoint` exclusion on infinitely many shrinking disks `ball c (2 * r k)`.

3. **Original Theorem 3 (`multiscale_shell_min_score_higher_powers_and_tsum_decay`):**
   - On every `MultiScaleShellCrowd c`, the witnessing chains `(m n, V n)` satisfy uniform min-score
     divergence (`∀ S, ∀ᶠ n, ∀ i, S < score c (V n i.castSucc)`) and higher-power vanishing
     (`∀ p ≥ 1, ∑ i, ((score c (V n i.castSucc))⁻¹) ^ p → 0`).
   - On every `VanishingL2DyadicKoebeChain c`, the weighted geometric-shell `ℓ²` series
     `∑' j : ℕ, ((16 : ℝ)⁻¹ ^ j) ^ 2 * ∑ i : Fin (m (k + j)), ((jac (V (k + j) i))⁻¹ / r (k + j)) ^ 2`
     is `Summable` for every `k : ℕ`, bounded by `144 * density_attr(c, 3 * r k)`, and converges to `0` as `k → ∞`.

4. **Original Theorem 4 (`positiveMultiScaleShellArea_null`):**
   Unconditional measure-zero elimination of `PositiveMultiScaleShellArea` on `Renorm.InfiniteReturns`:
   `ZeroAttractingDensity c → ¬PositiveMultiScaleShellArea c` and
   `volume {c : ℂ | Renorm.InfiniteReturns c ∧ PositiveMultiScaleShellArea c} = 0`.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_window_shell_cells`):**
   Upgrades Pass 132's exact equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   by splitting `remainingBoundary ∩ HasFixedScalePeer` into `MacroscopicWindowPeer ∧ ThickAt exceptional`
   vs `MicroscopicWindowPeer`, collapsing `Periods.hidden ∩ HasFixedScalePeer` to `MicroscopicWindowPeer`,
   and adding `¬PositiveMultiScaleShellArea c` to the `remainingBoundary` cascade cell.
-/

namespace MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge

noncomputable section

open scoped Topology Real ENNReal
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
open MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge
open MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge
open MandelbrotArea.QuadTransferMandatoryShellEscapeBridge
open MandelbrotArea.QuadTransferDyadicKoebeChainBridge
open MandelbrotArea.QuadTransferKoebeDensityNullBridge
open MandelbrotArea.QuadTransferKoebeMultiScalePerturbBridge
open MandelbrotArea.Periods

/-- Microscopic-window peer regime: `HasFixedScalePeer c` witnessed by `(U, D, r)` with
`r k → 0`, `jac (U k) → ∞`, `period (U k) → ∞`, and eventually `4 * r k ≤ dist c (central (U k)).val`. -/
@[expose] public def MicroscopicWindowPeer (c : ℂ) : Prop :=
  ∃ (U D : ℕ → ↑components) (r : ℕ → ℝ),
    (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
    Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
    Tendsto (fun k => jac (U k)) atTop atTop ∧
    Tendsto (fun k => period (U k)) atTop atTop ∧
    Tendsto r atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, 4 * r k ≤ dist c (central (U k)).val) ∧
    (∀ᶠ k in atTop,
      period (D k) = 2 * period (U k) ∧
      1 / 4 ≤ dist (central (D k)).val (central (U k)).val * jac (U k) ∧
      dist (central (D k)).val (central (U k)).val * jac (U k) < Double.cost + 1)

/-- Positive weighted multi-scale geometric-shell area at arbitrarily small scales `r k = r₀ * 16⁻ᵏ`. -/
@[expose] public def PositiveMultiScaleShellArea (c : ℂ) : Prop :=
  ∃ (r₀ η : ℝ), 0 < r₀ ∧ 0 < η ∧
    ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
      let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
      (∀ n, 1 ≤ m n) ∧
      (∀ n (i : Fin (m n)),
        ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
          attracting ∩ {z : ℂ | r n / 4 < dist c z ∧ dist c z < 3 * r n}) ∧
      (∀ n (i : Fin (m n)), period (V n i.succ) < period (V n i.castSucc)) ∧
      ∃ᶠ k in atTop, ∃ N : ℕ,
        η ≤ ∑ j ∈ Finset.range N, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
          (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)

/-- Original Theorem 1 (Front A on `Periods.hidden` — Pointwise Impossibility of `MacroscopicWindowPeer`
and Automatic Collapse to `MicroscopicWindowPeer`):
For every `c ∈ Periods.hidden`:
1. `¬MacroscopicWindowPeer c` (for ALL sequences `(U, r)` with `r k → 0`);
2. if `HasFixedScalePeer c`, then `MicroscopicWindowPeer c` holds, and there exist witnessing
   `(U, D, r)` with `Tendsto (fun k => r k / dist c (central (U k)).val) atTop (𝓝 0)` and
   eventual disjointness `Disjoint (ball (central (U k)).val (8 * r k)) (ball c (Metric.infDist c Mᶜ / 2))`. -/
public theorem hidden_not_macroscopicWindowPeer_and_microscopic_collapse
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    ¬MacroscopicWindowPeer c ∧
    (HasFixedScalePeer c →
      MicroscopicWindowPeer c ∧
      ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
        (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
        Tendsto (fun k => r k / dist c (central (U k)).val) atTop (𝓝 0) ∧
        ∀ᶠ k in atTop,
          Disjoint (ball (central (U k)).val (8 * r k)) (ball c (Metric.infDist c Mᶜ / 2))) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hdist_ge : ∀ U : ↑components, Metric.infDist c Mᶜ ≤ dist c (central U).val := hmax.2.2.2
  have hnot_mac : ¬MacroscopicWindowPeer c := by
    rintro ⟨U, r, _hwin, hr0, _hper, hfreq⟩
    have h4 : Tendsto (fun k => 4 * r k) atTop (𝓝 0) := by simpa using hr0.const_mul 4
    have hev : ∀ᶠ k in atTop, 4 * r k < Metric.infDist c Mᶜ := h4.eventually (gt_mem_nhds hR₀)
    obtain ⟨k, ⟨_hrpos, hlt⟩, h4lt⟩ := (hfreq.and_eventually hev).exists
    linarith [hdist_ge (U k)]
  refine ⟨hnot_mac, fun hpeer => ?_⟩
  obtain ⟨U, D, r, hwin, hrjac, hjac, hper, hr0, _htot, _hatom, _hloc, hD⟩ :=
    hasFixedScalePeer_perturb_limit_and_period_atTop hpeer
  have h4le : ∀ᶠ k in atTop, 4 * r k ≤ dist c (central (U k)).val := by
    have h4 : Tendsto (fun k => 4 * r k) atTop (𝓝 0) := by simpa using hr0.const_mul 4
    filter_upwards [h4.eventually (gt_mem_nhds hR₀)] with k hk
    exact hk.le.trans (hdist_ge (U k))
  have hratio0 : Tendsto (fun k => r k / dist c (central (U k)).val) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k => |r k| / Metric.infDist c Mᶜ) atTop (𝓝 0) := by
      have habs : Tendsto (fun k => |r k|) atTop (𝓝 0) := by simpa using hr0.abs
      simpa using habs.div_const (Metric.infDist c Mᶜ)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hdiv
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hR₀ (hdist_ge (U k)))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hR₀ (hdist_ge (U k))
  have hdisj : ∀ᶠ k in atTop,
      Disjoint (ball (central (U k)).val (8 * r k)) (ball c (Metric.infDist c Mᶜ / 2)) := by
    have h8 : Tendsto (fun k => 8 * r k) atTop (𝓝 0) := by simpa using hr0.const_mul 8
    filter_upwards [h8.eventually (gt_mem_nhds (half_pos hR₀))] with k hk
    rw [Set.disjoint_left]
    intro z hzU hzc
    rw [Metric.mem_ball] at hzU hzc
    have htri := dist_triangle c z (central (U k)).val
    rw [dist_comm c z] at htri
    linarith [hdist_ge (U k)]
  exact ⟨⟨U, D, r, hwin, hrjac, hjac, hper, hr0, h4le, hD⟩, U, r, hwin, hratio0, hdisj⟩

/-- Original Theorem 2 (Front A — Exhaustive `MacroscopicWindowPeer ∨ MicroscopicWindowPeer` Dichotomy):
Every `HasFixedScalePeer c` unconditionally satisfies `MacroscopicWindowPeer c ∨ MicroscopicWindowPeer c`,
and at every `c ∈ exceptional` with `ThickAt exceptional c` and `HasFixedScalePeer c`, either
`MicroscopicWindowPeer c` holds OR `MacroscopicWindowPeer c` holds with the full Pass 132
`Surgery.Threshold.lower` + `CubicLocation.no_either` uniform derivative exclusion. -/
public theorem hasFixedScalePeer_macroscopic_microscopic_dichotomy
    {c : ℂ} (hpeer : HasFixedScalePeer c) :
    (MacroscopicWindowPeer c ∨ MicroscopicWindowPeer c) ∧
    (c ∈ exceptional → ThickAt exceptional c →
      MicroscopicWindowPeer c ∨
      (MacroscopicWindowPeer c ∧
        ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
          Tendsto r atTop (𝓝 0) ∧
          Tendsto (fun k => period (U k)) atTop atTop ∧
          ∃ᶠ k in atTop,
            0 < r k ∧
            Schottky.clear c (4 * r k) (period (U k) - 1) ∧
            (∀ x ∈ ball c (2 * r k), ∀ i : ℕ, 914 * i ≤ period (U k) - 1 →
              1 ≤ Surgery.Threshold.fee i * ‖dyn x i‖ ∧ ¬DeepPoint x i) ∧
            (∀ i : ℕ, 914 * (i + 1) ≤ period (U k) - 1 →
              (2 * r k) * ‖deriv (critical i) c‖ ≤
                2 * (logPrice c i + logPrice c (i + 1)) * ‖critical i c‖))) := by
  have hdich : MacroscopicWindowPeer c ∨ MicroscopicWindowPeer c := by
    obtain ⟨U, D, r, hwin, hrjac, hjac, hper, hr0, _htot, _hatom, _hloc, hD⟩ :=
      hasFixedScalePeer_perturb_limit_and_period_atTop hpeer
    have hr_pos : ∀ᶠ k in atTop, 0 < r k := by
      filter_upwards [hrjac.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
      exact pos_of_mul_pos_left hk (jac_pos (U k)).le
    by_cases hfreq : ∃ᶠ k in atTop, dist c (central (U k)).val < 4 * r k
    · refine Or.inl ⟨U, r, hwin, hr0, hper, ?_⟩
      exact (hfreq.and_eventually hr_pos).mono fun _ h => ⟨h.2, h.1⟩
    · rw [Filter.not_frequently] at hfreq
      refine Or.inr ⟨U, D, r, hwin, hrjac, hjac, hper, hr0, ?_, hD⟩
      exact hfreq.mono fun _ h => not_lt.mp h
  refine ⟨hdich, fun hcex hthick => ?_⟩
  rcases hdich with hmac | hmic
  · exact Or.inr ⟨hmac, hasFixedScalePeer_macroscopicWindow_threshold_and_cubic_bound hcex hthick hmac⟩
  · exact Or.inl hmic

/-- Original Theorem 3 (Front B — Uniform Min-Score Divergence, Higher-Power Score-Reciprocal
Vanishing, and `Summable`/`tsum` Weighted Geometric-Shell Decay):
1. On every `MultiScaleShellCrowd c`, the witnessing chains `(m n, V n)` satisfy uniform
   min-score divergence (`∀ S, ∀ᶠ n, ∀ i, S < score c (V n i.castSucc)`) and higher-power
   vanishing (`∀ p ≥ 1, ∑ i, ((score c (V n i.castSucc))⁻¹) ^ p → 0`).
2. On every `VanishingL2DyadicKoebeChain c`, the weighted geometric-shell `ℓ²` series is
   `Summable` for every `k : ℕ`, bounded above by `144 * density_attr(c, 3 * r k)`, and
   its `tsum` converges to `0` as `k → ∞`. -/
public theorem multiscale_shell_min_score_higher_powers_and_tsum_decay :
    (∀ {c : ℂ}, MultiScaleShellCrowd c →
      ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
        (∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc)) ∧
        (∀ p : ℕ, 1 ≤ p →
          Tendsto (fun n => ∑ i : Fin (m n), ((score c (V n i.castSucc))⁻¹) ^ p) atTop (𝓝 0))) ∧
    (∀ {c : ℂ}, VanishingL2DyadicKoebeChain c →
      ∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
        ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
          let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
          (∀ k : ℕ,
            Summable (fun j : ℕ => (((16 : ℝ)⁻¹) ^ j) ^ 2 *
              (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)) ∧
            (∑' j : ℕ, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
              (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)) ≤
              144 * (volume.real (attracting ∩ ball c (3 * r k)) / (π * (3 * r k) ^ 2))) ∧
          Tendsto (fun k : ℕ =>
            ∑' j : ℕ, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
              (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)) atTop (𝓝 0)) := by
  constructor
  · rintro c ⟨C₀, r₀, _hC₀, hr₀, m, V, _hm1, hball, _hl1, hharm0, _hm⟩
    have hsc_pos : ∀ n (i : Fin (m n)), 0 < score c (V n i.castSucc) := by
      intro n i
      have hjac_pos : 0 < jac (V n i.castSucc) := jac_pos _
      have hmem : (central (V n i.castSucc)).val ∈
          ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) :=
        Metric.mem_ball_self (div_pos one_pos (by linarith))
      have hd_pos : 0 < dist c (central (V n i.castSucc)).val := by
        have hlo := (hball n i hmem).2.1
        have hr_pos : 0 < r₀ * ((16 : ℝ)⁻¹) ^ n := by positivity
        linarith
      change 0 < (dist c (central (V n i.castSucc)).val * jac (V n i.castSucc)) ^ 2
      positivity
    have hmin : ∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc) := by
      intro S
      let S' : ℝ := max S 1
      have hS'_pos : 0 < S' := lt_of_lt_of_le zero_lt_one (le_max_right S 1)
      filter_upwards [hharm0.eventually (gt_mem_nhds (inv_pos.mpr hS'_pos))] with n hn i
      have hsingle : (score c (V n i.castSucc))⁻¹ ≤
          ∑ j : Fin (m n), (score c (V n j.castSucc))⁻¹ :=
        Finset.single_le_sum (f := fun j : Fin (m n) => (score c (V n j.castSucc))⁻¹)
          (fun j _ => inv_nonneg.mpr (hsc_pos n j).le) (Finset.mem_univ i)
      have hlt : (score c (V n i.castSucc))⁻¹ < S'⁻¹ := hsingle.trans_lt hn
      have hS'_lt : S' < score c (V n i.castSucc) :=
        (inv_lt_inv₀ (hsc_pos n i) hS'_pos).mp hlt
      exact (le_max_left S 1).trans_lt hS'_lt
    have hpow : ∀ p : ℕ, 1 ≤ p →
        Tendsto (fun n => ∑ i : Fin (m n), ((score c (V n i.castSucc))⁻¹) ^ p) atTop (𝓝 0) := by
      intro p hp
      have hev_le1 : ∀ᶠ n in atTop,
          ∑ i : Fin (m n), ((score c (V n i.castSucc))⁻¹) ^ p ≤
            ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ := by
        filter_upwards [hmin 1] with n hn
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (score c (V n i.castSucc))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]
          exact Or.inr (hn i).le
        have hnn : 0 ≤ (score c (V n i.castSucc))⁻¹ := inv_nonneg.mpr (hsc_pos n i).le
        exact pow_le_of_le_one hnn h1 (by omega)
      refine squeeze_zero'
        (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ =>
          pow_nonneg (inv_nonneg.mpr (hsc_pos n i).le) p)
        hev_le1 hharm0
    exact ⟨m, V, hmin, hpow⟩
  · intro c hv
    have hzd : ZeroAttractingDensity c := hv.2.1
    obtain ⟨_hmsc, C₀, r₀, hC₀, hr₀, m, V, _hdisj, hmulti⟩ :=
      vanishingL2_dyadic_multiscale_disjoint_shells hv
    let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
    have hr_pos : ∀ n, 0 < r n := fun n => by dsimp only [r]; positivity
    have hr_tendsto : Tendsto r atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hr_pos⟩
      have hpow : Tendsto (fun n : ℕ => ((16 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa [r] using hpow.const_mul r₀
    have hdens3_zero : Tendsto (fun k : ℕ =>
        volume.real (attracting ∩ ball c (3 * r k)) / (π * (3 * r k) ^ 2)) atTop (𝓝 0) := by
      have hmul3 : Tendsto (fun k : ℕ => (3 : ℝ) * r k) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k => mul_pos (by norm_num) (hr_pos k)⟩
        have h0 : Tendsto (fun k : ℕ => (3 : ℝ) * r k) atTop (𝓝 ((3 : ℝ) * 0)) :=
          tendsto_const_nhds.mul (tendsto_nhdsWithin_iff.mp hr_tendsto).1
        rwa [mul_zero] at h0
      exact hzd.comp hmul3
    have htsum_k : ∀ k : ℕ,
        Summable (fun j : ℕ => (((16 : ℝ)⁻¹) ^ j) ^ 2 *
          (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)) ∧
        (∑' j : ℕ, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
          (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)) ≤
          144 * (volume.real (attracting ∩ ball c (3 * r k)) / (π * (3 * r k) ^ 2)) := by
      intro k
      let f : ℕ → ℝ := fun j => (((16 : ℝ)⁻¹) ^ j) ^ 2 *
        (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)
      have hf_nn : ∀ j, 0 ≤ f j := fun j =>
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hbd : ∀ N : ℕ, ∑ j ∈ Finset.range N, f j ≤
          144 * (volume.real (attracting ∩ ball c (3 * r k)) / (π * (3 * r k) ^ 2)) :=
        fun N => hmulti k N
      have hsum : Summable f := summable_of_sum_range_le hf_nn hbd
      exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbd⟩
    have htsum_zero : Tendsto (fun k : ℕ =>
        ∑' j : ℕ, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
          (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => tsum_nonneg fun j =>
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (fun k => (htsum_k k).2) ?_
      simpa using hdens3_zero.const_mul 144
    exact ⟨C₀, r₀, hC₀, hr₀, m, V, htsum_k, htsum_zero⟩

/-- Original Theorem 4 (Front B — Unconditional Measure-Zero Elimination of
`PositiveMultiScaleShellArea` on `Renorm.InfiniteReturns`):
- `ZeroAttractingDensity c → ¬PositiveMultiScaleShellArea c`,
- `volume {c : ℂ | Renorm.InfiniteReturns c ∧ PositiveMultiScaleShellArea c} = 0`. -/
public theorem positiveMultiScaleShellArea_null :
    (∀ {c : ℂ}, ZeroAttractingDensity c → ¬PositiveMultiScaleShellArea c) ∧
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ PositiveMultiScaleShellArea c} = 0 := by
  have hneg : ∀ {c : ℂ}, ZeroAttractingDensity c → ¬PositiveMultiScaleShellArea c := by
    intro c hzd ⟨r₀, η, hr₀, hη, m, V, _hm1, hsub_ann, hper, hfreq⟩
    let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
    have hr_pos : ∀ n, 0 < r n := fun n => by dsimp only [r]; positivity
    have hdisj_ann : Pairwise (fun a b : ℕ =>
        Disjoint
          {z : ℂ | r a / 4 < dist c z ∧ dist c z < 3 * r a}
          {z : ℂ | r b / 4 < dist c z ∧ dist c z < 3 * r b}) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro z hza hzb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : r b ≤ r a / 16 := by
          have hpow : ((16 : ℝ)⁻¹) ^ b ≤ ((16 : ℝ)⁻¹) ^ (a + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
          have h1 : r b ≤ r (a + 1) := mul_le_mul_of_nonneg_left hpow hr₀.le
          have h2 : r (a + 1) = r a / 16 := by dsimp only [r]; rw [pow_succ]; ring
          linarith
        linarith [hza.1, hzb.2, hr_pos a]
      · have hle : r a ≤ r b / 16 := by
          have hpow : ((16 : ℝ)⁻¹) ^ a ≤ ((16 : ℝ)⁻¹) ^ (b + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hgt
          have h1 : r a ≤ r (b + 1) := mul_le_mul_of_nonneg_left hpow hr₀.le
          have h2 : r (b + 1) = r b / 16 := by dsimp only [r]; rw [pow_succ]; ring
          linarith
        linarith [hzb.1, hza.2, hr_pos b]
    have hpair_V : ∀ n : ℕ, Pairwise (fun i j : Fin (m n) =>
        Disjoint
          (ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))))
          (ball (central (V n j.castSucc)).val (1 / (4 * jac (V n j.castSucc))))) := by
      intro n i j hij
      have hper_anti : ∀ {a b : Fin (m n + 1)}, a < b → period (V n b) < period (V n a) := by
        intro a b hab
        have hstep : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d + 1 < m n + 1),
            period (V n ⟨k + d + 1, hk⟩) < period (V n ⟨k, by omega⟩) := by
          intro d
          induction d with
          | zero => intro k hk; exact hper n ⟨k, by omega⟩
          | succ d ih =>
            intro k hk
            exact (hper n ⟨k + d + 1, by omega⟩).trans (ih k (by omega))
        have hlt : a.val < b.val := hab
        have hres := hstep (b.val - a.val - 1) a.val (by omega)
        have hb_eq : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin (m n + 1)) = b :=
          Fin.ext (by dsimp; omega)
        have ha_eq : (⟨a.val, by omega⟩ : Fin (m n + 1)) = a := Fin.ext rfl
        rwa [hb_eq, ha_eq] at hres
      have hne : V n i.castSucc ≠ V n j.castSucc := by
        intro heq
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hp := hper_anti (show i.castSucc < j.castSucc from hlt)
          rw [heq] at hp
          exact lt_irrefl _ hp
        · have hp := hper_anti (show j.castSucc < i.castSucc from hgt)
          rw [heq] at hp
          exact lt_irrefl _ hp
      have hdisj : Disjoint (V n i.castSucc).val (V n j.castSucc).val :=
        components_disjoint (V n i.castSucc).property (V n j.castSucc).property
          (fun e => hne (Subtype.ext e))
      exact hdisj.mono (center_estimate (V n i.castSucc)).1 (center_estimate (V n j.castSucc)).1
    have hbound : ∀ k N : ℕ,
        ∑ j ∈ Finset.range N, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
          (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2) ≤
          144 * (volume.real (attracting ∩ ball c (3 * r k)) / (π * (3 * r k) ^ 2)) := by
      intro k N
      have hvol_shell : ∀ j : ℕ,
          (π / 16) * r (k + j) ^ 2 *
            (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2) ≤
            volume.real (attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) := by
        intro j
        have hU_sub : (⋃ i ∈ (Finset.univ : Finset (Fin (m (k + j)))),
            ball (central (V (k + j) i.castSucc)).val (1 / (4 * jac (V (k + j) i.castSucc)))) ⊆
              attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)} := by
          intro z hz
          simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hz
          obtain ⟨i, hi⟩ := hz
          exact hsub_ann (k + j) i hi
        have hfin_target : volume (attracting ∩
            {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) ≠ ⊤ :=
          ne_top_of_le_ne_top (measure_ball_lt_top (x := c) (r := 3 * r (k + j))).ne
            (measure_mono fun z hz => by rw [Metric.mem_ball, dist_comm]; exact hz.2.2)
        have henn : ∑ i : Fin (m (k + j)),
            volume (ball (central (V (k + j) i.castSucc)).val (1 / (4 * jac (V (k + j) i.castSucc)))) ≤
              volume (attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) := by
          rw [← measure_biUnion_finset (fun a _ b _ hab => hpair_V (k + j) hab)
            (fun _ _ => measurableSet_ball)]
          exact measure_mono hU_sub
        have hreal := ENNReal.toReal_mono hfin_target henn
        rw [ENNReal.toReal_sum (fun _ _ => measure_ball_lt_top.ne)] at hreal
        have hlhs : (π / 16) * r (k + j) ^ 2 *
            (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2) =
            ∑ i : Fin (m (k + j)),
              volume.real (ball (central (V (k + j) i.castSucc)).val
                (1 / (4 * jac (V (k + j) i.castSucc)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hjac : 0 < jac (V (k + j) i.castSucc) := jac_pos _
          have hrad_nn : 0 ≤ 1 / (4 * jac (V (k + j) i.castSucc)) := by positivity
          rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal hrad_nn, ENNReal.coe_toReal, NNReal.coe_real_pi]
          field_simp [hjac.ne', (hr_pos (k + j)).ne']
          ring
        rw [hlhs]
        simpa [measureReal_def] using hreal
      have hsum_ann : ∑ j ∈ Finset.range N,
          volume.real (attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) ≤
            volume.real (attracting ∩ ball c (3 * r k)) := by
        have hmeas_j : ∀ j : ℕ,
            MeasurableSet (attracting ∩
              {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) := fun j =>
          attracting_open.measurableSet.inter
            ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
              (isOpen_lt (continuous_const.dist continuous_id) continuous_const)).measurableSet
        have hpair_j : Set.Pairwise (Finset.range N : Set ℕ) fun a b =>
            Disjoint
              (attracting ∩ {z : ℂ | r (k + a) / 4 < dist c z ∧ dist c z < 3 * r (k + a)})
              (attracting ∩ {z : ℂ | r (k + b) / 4 < dist c z ∧ dist c z < 3 * r (k + b)}) := by
          intro a _ b _ hab
          exact (hdisj_ann (by omega : k + a ≠ k + b)).mono Set.inter_subset_right Set.inter_subset_right
        have hU_sub : (⋃ j ∈ Finset.range N,
            attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) ⊆
              attracting ∩ ball c (3 * r k) := by
          intro z hz
          simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hz
          obtain ⟨j, _hj, hz_attr, _hlo, hhi⟩ := hz
          refine ⟨hz_attr, ?_⟩
          rw [Metric.mem_ball, dist_comm]
          have hr_kj : r (k + j) ≤ r k := by
            dsimp only [r]
            rw [pow_add]
            have hpow : ((16 : ℝ)⁻¹) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
            calc r₀ * (((16 : ℝ)⁻¹) ^ k * ((16 : ℝ)⁻¹) ^ j)
                ≤ r₀ * (((16 : ℝ)⁻¹) ^ k * 1) := by gcongr
              _ = r₀ * ((16 : ℝ)⁻¹) ^ k := by ring
          linarith
        have hfin_ball : volume (attracting ∩ ball c (3 * r k)) ≠ ⊤ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
        have hfin_j : ∀ j ∈ Finset.range N,
            volume (attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) ≠ ⊤ :=
          fun j _ => ne_top_of_le_ne_top (measure_ball_lt_top (x := c) (r := 3 * r (k + j))).ne
            (measure_mono fun z hz => by rw [Metric.mem_ball, dist_comm]; exact hz.2.2)
        have henn : ∑ j ∈ Finset.range N,
            volume (attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) ≤
              volume (attracting ∩ ball c (3 * r k)) := by
          rw [← measure_biUnion_finset hpair_j (fun j _ => hmeas_j j)]
          exact measure_mono hU_sub
        have hreal := ENNReal.toReal_mono hfin_ball henn
        rw [ENNReal.toReal_sum hfin_j] at hreal
        simpa [measureReal_def] using hreal
      have hsum_comb : (π / 16) * r k ^ 2 *
          (∑ j ∈ Finset.range N, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
            (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)) ≤
          volume.real (attracting ∩ ball c (3 * r k)) := by
        have hlhs : (π / 16) * r k ^ 2 *
            (∑ j ∈ Finset.range N, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
              (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2)) =
            ∑ j ∈ Finset.range N, (π / 16) * r (k + j) ^ 2 *
              (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hr_eq : r (k + j) = r k * ((16 : ℝ)⁻¹) ^ j := by dsimp only [r]; rw [pow_add]; ring
          rw [hr_eq]; ring
        rw [hlhs]
        exact (Finset.sum_le_sum fun j _ => hvol_shell j).trans hsum_ann
      have hfac_pos : 0 < (π / 16) * r k ^ 2 := by have := hr_pos k; positivity
      have hrew : 144 * (volume.real (attracting ∩ ball c (3 * r k)) / (π * (3 * r k) ^ 2)) =
          volume.real (attracting ∩ ball c (3 * r k)) / ((π / 16) * r k ^ 2) := by
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi, (hr_pos k).ne']
        ring
      rw [hrew, le_div_iff₀ hfac_pos, mul_comm]
      exact hsum_comb
    have hr_tendsto : Tendsto r atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hr_pos⟩
      have hpow : Tendsto (fun n : ℕ => ((16 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa [r] using hpow.const_mul r₀
    have h144 : Tendsto (fun k : ℕ =>
        144 * (volume.real (attracting ∩ ball c (3 * r k)) / (π * (3 * r k) ^ 2))) atTop (𝓝 0) := by
      have hmul3 : Tendsto (fun k : ℕ => (3 : ℝ) * r k) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k => mul_pos (by norm_num) (hr_pos k)⟩
        have h0 : Tendsto (fun k : ℕ => (3 : ℝ) * r k) atTop (𝓝 ((3 : ℝ) * 0)) :=
          tendsto_const_nhds.mul (tendsto_nhdsWithin_iff.mp hr_tendsto).1
        rwa [mul_zero] at h0
      simpa using (hzd.comp hmul3).const_mul 144
    obtain ⟨k, ⟨N, hN_ge⟩, hk_lt⟩ := (hfreq.and_eventually (h144.eventually (gt_mem_nhds hη))).exists
    exact (hN_ge.trans (hbound k N)).not_gt hk_lt
  have hnull : volume {c : ℂ | Renorm.InfiniteReturns c ∧ PositiveMultiScaleShellArea c} = 0 := by
    refine measure_mono_null (fun c hc => ?_) ae_zero_attracting_density_of_exceptional.2
    exact ⟨hc.1, fun hzd => hneg hzd hc.2⟩
  exact ⟨hneg, hnull⟩

/-- Original Theorem 5 (Upgraded Exact 5-Cell Decomposition for `volume {c | InfiniteReturns c} = 0`):
Splits `remainingBoundary ∩ HasFixedScalePeer` into `MacroscopicWindowPeer ∧ ThickAt exceptional`
vs `MicroscopicWindowPeer`, collapses `Periods.hidden ∩ HasFixedScalePeer` to `MicroscopicWindowPeer`
(pointwise eliminating `MacroscopicWindowPeer` on `Periods.hidden`), and adds
`¬PositiveMultiScaleShellArea c` to the `remainingBoundary` cascade cell. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_window_shell_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} = 0 := by
  rw [positiveHarmonicScoreChain_null_and_fourfold_multiscale_cells.2.2]
  have hnot_thick_null : volume {c : ℂ | Renorm.InfiniteReturns c ∧ ¬ThickAt exceptional c} = 0 := by
    have hthick : ∀ᵐ c : ℂ ∂volume.restrict exceptional, ThickAt exceptional c := thick_ae exceptional
    have h0 : volume (exceptional ∩ {c : ℂ | ¬ThickAt exceptional c}) = 0 := by
      have h1 : (volume.restrict exceptional) {c : ℂ | ¬ThickAt exceptional c} = 0 := by
        simpa only [ae_iff, not_not] using hthick
      rwa [Measure.restrict_apply' (by
        have hM : MeasurableSet M := (M_eq_multibrot ▸ isCompact_multibrot.isClosed).measurableSet
        exact hM.diff attracting_open.measurableSet), Set.inter_comm] at h1
    refine measure_mono_null (fun c hc => ?_) h0
    exact ⟨hc.1.exceptional_mem, hc.2⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, h4⟩
    · refine measure_mono_null (fun c hc => ?_) h1
      exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h1
      exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h2
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h3
      exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  · rintro ⟨h1a, h1b, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, h4⟩
    · refine measure_mono_null (fun c hc => ?_)
        (measure_union_null hnot_thick_null (measure_union_null h1a h1b))
      rcases (hasFixedScalePeer_macroscopic_microscopic_dichotomy hc.2.2).1 with hmac | hmic
      · by_cases ht : ThickAt exceptional c
        · exact Or.inr (Or.inl ⟨hc.1, hc.2.1, hc.2.2, hmac, ht⟩)
        · exact Or.inl ⟨hc.1, ht⟩
      · exact Or.inr (Or.inr ⟨hc.1, hc.2.1, hc.2.2, hmic⟩)
    · refine measure_mono_null (fun c hc => ?_) h2
      have hna := positiveMultiScaleShellArea_null.1 hc.2.2.2.2.1.2.1
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2, hna⟩
    · refine measure_mono_null (fun c hc => ?_) h3
      have hmic := ((hidden_not_macroscopicWindowPeer_and_microscopic_collapse hc.2.1).2 hc.2.2).1
      exact ⟨hc.1, hc.2.1, hc.2.2, hmic⟩

end

end MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge
