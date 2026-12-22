module

public import MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge
public import MandelbrotArea.QuadTransferZeroFreeCauchyBridge
public import MandelbrotArea.QuadTransferCubicPrefixProximityBridge
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 134: Zero-Free Cauchy/Cubic Signed-Prefix Bounds on Macroscopic-Window Peers & Satellite Perturbation-Density Lock on Microscopic-Window Peers

Building directly on Pass 133 (`QuadTransferKoebeWindowShellSplitBridge.lean`):

1. **Original Theorem 1 (`macroscopicWindowPeer_zero_free_cauchy_and_signed_prefix_bound`):**
   At every `c ∈ exceptional` with `ThickAt exceptional c` and `MacroscopicWindowPeer c` (Cell 1),
   combining `Density.disk_bound` with `clear_disk_critical_deriv_sq_bound` and
   `clear_disk_signed_prefix_cubic_bound` yields, for every `a ∈ (0, 1)`, a radius `δ > 0` and
   infinitely many shrinking clear disks `ball c (4 * r k)` on which, for ALL `q < period (U k) - 1`
   with `R := min (4 * r k) (δ * a ^ q)`:
   - `(‖deriv (critical q) c‖ * R) ^ 2 ≤ 264 * ‖critical q c‖`, and
   - `‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * R ^ 2 ≤ 132 * ‖dyn c (q + 1)‖`.

2. **Original Theorem 2 (`macroscopicWindowPeer_exponential_scale_deriv_bound`):**
   Specializes Theorem 1 to the regime `δ * a ^ q ≤ 4 * r k` (`q < period (U k) - 1`), yielding
   the `r k`-independent exponential-scale derivative and signed-prefix bounds:
   - `(‖deriv (critical q) c‖ * (δ * a ^ q)) ^ 2 ≤ 264 * ‖critical q c‖`, and
   - `‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * (δ * a ^ q) ^ 2 ≤ 132 * ‖dyn c (q + 1)‖`.

3. **Original Theorem 3 (`microscopicWindowPeer_satellite_ratio_and_perturb_lock`):**
   On every `MicroscopicWindowPeer c` (Cells 2 & 4), witnessing `(U, D, r)` satisfy:
   - `Tendsto (fun k => dist (central (D k)).val (central (U k)).val / r k) atTop (𝓝 0)`,
   - `Tendsto (fun k => dist c (central (D k)).val / dist c (central (U k)).val) atTop (𝓝 1)`,
   - `Perturbation.totalError (U k) → 0`, `Perturbation.atomError (U k) → 0`, and
     `Perturbation.localTotal (U k) → -2 * (volume.real attracting : ℂ)`.

4. **Original Theorem 4 (`microscopicWindowPeer_paired_koebe_density_bound`):**
   On every `c ∈ remainingBoundary` with `HasFixedScalePeer c ∧ ZeroAttractingDensity c`
   (a.e. in Cell 2), the disjoint Koebe balls of `U k` and its period-doubling satellite `D k` both lie in
   `attracting ∩ ball c (2 * dist c (central (U k)).val)` eventually, forcing
   `(score c (U k))⁻¹ + (score c (D k))⁻¹ ≤ 256 * density_attr(c, 2 * dist c (central (U k)).val) → 0`.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_cauchy_perturb_cells`):**
   Upgrades Pass 133's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   by equipping Cell 1 with `ZeroFreeCauchyMacroWindow c` and Cell 2 with `ZeroAttractingDensity c`.
-/

namespace MandelbrotArea.QuadTransferKoebeCauchyHarnackPeerBridge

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
open MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge

/-- Simultaneous zero-free Cauchy derivative and cubic signed-prefix bounds on shrinking
macroscopic-window disks at parameter `c`. -/
@[expose] public def ZeroFreeCauchyMacroWindow (c : ℂ) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 →
    ∃ (δ : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
      0 < δ ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      ∃ᶠ k in atTop,
        0 < r k ∧
        ∀ q : ℕ, q + 1 ≤ period (U k) - 1 →
          let R : ℝ := min (4 * r k) (δ * a ^ q)
          (‖deriv (critical q) c‖ * R) ^ 2 ≤ 264 * ‖critical q c‖ ∧
          ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * R ^ 2 ≤
            132 * ‖dyn c (q + 1)‖

/-- Original Theorem 1 (Cell 1 — Zero-Free Cauchy Derivative & Cubic Signed-Prefix Bounds on
`MacroscopicWindowPeer ∧ ThickAt exceptional`):
At every `c ∈ exceptional` with `ThickAt exceptional c` and `MacroscopicWindowPeer c`,
`ZeroFreeCauchyMacroWindow c` holds unconditionally. -/
public theorem macroscopicWindowPeer_zero_free_cauchy_and_signed_prefix_bound
    {c : ℂ} (hcex : c ∈ exceptional) (hthick : ThickAt exceptional c)
    (hmac : MacroscopicWindowPeer c) :
    ZeroFreeCauchyMacroWindow c := by
  intro a ha0 ha1
  obtain ⟨δ, hδ, hdisks⟩ := disk_bound (S := exceptional) (fun _ hx => hx.1) hcex hthick ha0 ha1
  obtain ⟨U, r, hr0, hper, hfreq⟩ :=
    hasFixedScalePeer_macroscopicWindow_threshold_and_cubic_bound hcex hthick hmac
  have hnz : ∀ j : ℕ, dyn c j ≠ 0 := fun j => (Visits.no_short_of_out hcex.2 j).nonzero
  refine ⟨δ, U, r, hδ, hr0, hper, hfreq.mono ?_⟩
  rintro k ⟨hrpos, hcl, _hball, _hderiv⟩
  refine ⟨hrpos, fun q hq => ?_⟩
  let R : ℝ := min (4 * r k) (δ * a ^ q)
  have hR_pos : 0 < R := lt_min (by positivity) (by positivity)
  have hclr_q : clear c R (q + 1) := by
    intro t ht i hi
    have ht4 : t ∈ ball c (4 * r k) := by
      rw [Metric.mem_ball] at ht ⊢
      exact ht.trans_le (min_le_left _ _)
    exact hcl t ht4 i (lt_of_lt_of_le hi hq)
  have hbd_q : ∀ w ∈ ball c R, ‖critical q w‖ ≤ 3 := by
    intro w hw
    have hw_cb : w ∈ closedBall c (δ * a ^ q) := by
      rw [Metric.mem_closedBall]
      exact (Metric.mem_ball.mp hw).le.trans (min_le_right _ _)
    exact hdisks q w hw_cb
  have h1 := clear_disk_critical_deriv_sq_bound hR_pos (by norm_num : (0 : ℝ) < 3) hclr_q hbd_q
  have h2 := clear_disk_signed_prefix_cubic_bound hR_pos (by norm_num : (0 : ℝ) < 3) hnz hclr_q hbd_q
  exact ⟨by linarith, by linarith⟩

/-- Original Theorem 2 (Cell 1 — `r k`-Independent Exponential-Scale Derivative & Signed-Prefix
Bounds on `MacroscopicWindowPeer ∧ ThickAt exceptional`):
For every `a ∈ (0, 1)`, there exist `δ > 0`, `U, r` with `r k → 0` and `period (U k) → ∞` such that
infinitely often, for ALL `q` with `q + 1 ≤ period (U k) - 1` and `δ * a ^ q ≤ 4 * r k`:
- `(‖deriv (critical q) c‖ * (δ * a ^ q)) ^ 2 ≤ 264 * ‖critical q c‖`, and
- `‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * (δ * a ^ q) ^ 2 ≤ 132 * ‖dyn c (q + 1)‖`. -/
public theorem macroscopicWindowPeer_exponential_scale_deriv_bound
    {c : ℂ} (hcex : c ∈ exceptional) (hthick : ThickAt exceptional c)
    (hmac : MacroscopicWindowPeer c) :
    ∀ a : ℝ, 0 < a → a < 1 →
      ∃ (δ : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
        0 < δ ∧
        Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun k => period (U k)) atTop atTop ∧
        ∃ᶠ k in atTop,
          0 < r k ∧
          ∀ q : ℕ, q + 1 ≤ period (U k) - 1 → δ * a ^ q ≤ 4 * r k →
            (‖deriv (critical q) c‖ * (δ * a ^ q)) ^ 2 ≤ 264 * ‖critical q c‖ ∧
            ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * (δ * a ^ q) ^ 2 ≤
              132 * ‖dyn c (q + 1)‖ := by
  intro a ha0 ha1
  obtain ⟨δ, U, r, hδ, hr0, hper, hfreq⟩ :=
    macroscopicWindowPeer_zero_free_cauchy_and_signed_prefix_bound hcex hthick hmac a ha0 ha1
  refine ⟨δ, U, r, hδ, hr0, hper, hfreq.mono ?_⟩
  rintro k ⟨hrpos, hqall⟩
  refine ⟨hrpos, fun q hq hle => ?_⟩
  have hres := hqall q hq
  have hmin : min (4 * r k) (δ * a ^ q) = δ * a ^ q := min_eq_right hle
  simpa [hmin] using hres

/-- Original Theorem 3 (Cells 2 & 4 — Satellite Distance-Ratio Lock, Collapse Inside `Shape.Window`,
and `PerturbLimit` Baby-Mandelbrot Convergence on `MicroscopicWindowPeer c`):
On every `MicroscopicWindowPeer c`, there exist witnessing `(U, D, r)` with:
- `dist (central (D k)).val (central (U k)).val / r k → 0`,
- `dist c (central (D k)).val / dist c (central (U k)).val → 1`,
- `Perturbation.totalError (U k) → 0`, `Perturbation.atomError (U k) → 0`, and
  `Perturbation.localTotal (U k) → -2 * (volume.real attracting : ℂ)`. -/
public theorem microscopicWindowPeer_satellite_ratio_and_perturb_lock
    {c : ℂ} (hmic : MicroscopicWindowPeer c) :
    ∃ (U D : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      (∀ᶠ k in atTop, 4 * r k ≤ dist c (central (U k)).val) ∧
      Tendsto (fun k => dist (central (D k)).val (central (U k)).val / r k) atTop (𝓝 0) ∧
      Tendsto (fun k => dist c (central (D k)).val / dist c (central (U k)).val) atTop (𝓝 1) ∧
      Tendsto (fun k => Perturbation.totalError (U k)) atTop (𝓝 0) ∧
      Tendsto (fun k => Perturbation.atomError (U k)) atTop (𝓝 0) ∧
      Tendsto (fun k => Perturbation.localTotal (U k)) atTop
        (𝓝 (-2 * (volume.real attracting : ℂ))) := by
  obtain ⟨U, D, r, hwin, hrjac, _hjac, _hper, _hr0, h4le, hD⟩ := hmic
  have hr_pos : ∀ᶠ k in atTop, 0 < r k := by
    filter_upwards [hrjac.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact pos_of_mul_pos_left hk (jac_pos (U k)).le
  have hDU_div_r : Tendsto (fun k => dist (central (D k)).val (central (U k)).val / r k) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k => (Double.cost + 1) / (r k * jac (U k))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hrjac).const_mul (Double.cost + 1)
    refine squeeze_zero' (hr_pos.mono fun k hk => div_nonneg dist_nonneg hk.le) ?_ hinv
    filter_upwards [hr_pos, hD] with k hk hDk
    have hjac_pos : 0 < jac (U k) := jac_pos (U k)
    rw [div_le_div_iff₀ hk (mul_pos hk hjac_pos)]
    have h1 : dist (central (D k)).val (central (U k)).val * (r k * jac (U k)) =
        (dist (central (D k)).val (central (U k)).val * jac (U k)) * r k := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hDk.2.2.le hk.le
  have hDU_div_d : Tendsto (fun k => dist (central (D k)).val (central (U k)).val /
      dist c (central (U k)).val) atTop (𝓝 0) := by
    have hquarter : Tendsto (fun k => (1 / 4 : ℝ) * (dist (central (D k)).val (central (U k)).val / r k))
        atTop (𝓝 0) := by simpa using hDU_div_r.const_mul (1 / 4 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg dist_nonneg dist_nonneg) ?_ hquarter
    filter_upwards [hr_pos, h4le] with k hk h4k
    have h1 : dist (central (D k)).val (central (U k)).val / dist c (central (U k)).val ≤
        dist (central (D k)).val (central (U k)).val / (4 * r k) :=
      div_le_div_of_nonneg_left dist_nonneg (by positivity) h4k
    have h2 : dist (central (D k)).val (central (U k)).val / (4 * r k) =
        (1 / 4 : ℝ) * (dist (central (D k)).val (central (U k)).val / r k) := by ring
    linarith
  have hratio1 : Tendsto (fun k => dist c (central (D k)).val / dist c (central (U k)).val) atTop (𝓝 1) := by
    have hlo : Tendsto (fun k => 1 - dist (central (D k)).val (central (U k)).val /
        dist c (central (U k)).val) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hDU_div_d
      rwa [sub_zero] at h
    have hhi : Tendsto (fun k => 1 + dist (central (D k)).val (central (U k)).val /
        dist c (central (U k)).val) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hDU_div_d
      rwa [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hr_pos, h4le] with k hk h4k
      have hd_pos : 0 < dist c (central (U k)).val := by linarith
      have htri := dist_triangle c (central (D k)).val (central (U k)).val
      rw [sub_le_iff_le_add, ← add_div, one_le_div hd_pos]
      linarith
    · filter_upwards [hr_pos, h4le] with k hk h4k
      have hd_pos : 0 < dist c (central (U k)).val := by linarith
      have htri := dist_triangle c (central (U k)).val (central (D k)).val
      rw [dist_comm (central (U k)).val (central (D k)).val] at htri
      rw [← div_self hd_pos.ne', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
  have htot : Tendsto (fun k => Perturbation.totalError (U k)) atTop (𝓝 0) :=
    Perturbation.exact_limit hwin hrjac
  have hunw := Perturbation.unweighted hwin hrjac
  have hloc : Tendsto (fun k => Perturbation.localTotal (U k)) atTop
      (𝓝 (-2 * (volume.real attracting : ℂ))) := by
    have h : Tendsto (fun k => Perturbation.localTotal (U k)) atTop (𝓝 Shape.radialTotal) := hunw.2
    rwa [Shape.radial_eq] at h
  exact ⟨U, D, r, hwin, h4le, hDU_div_r, hratio1, htot, hunw.1, hloc⟩

/-- Original Theorem 4 (Cell 2 — Paired Koebe-Ball Density Bound on
`remainingBoundary ∩ HasFixedScalePeer ∩ ZeroAttractingDensity`):
On every `c ∈ remainingBoundary` with `HasFixedScalePeer c` and `ZeroAttractingDensity c`,
there exist witnessing `(U, D)` with `d k := dist c (central (U k)).val → 0` such that eventually:
- `(score c (U k))⁻¹ + (score c (D k))⁻¹ ≤ 256 * (volume.real (attracting ∩ ball c (2 * d k)) / (π * (2 * d k) ^ 2))`,
- and `Tendsto (fun k => (score c (U k))⁻¹ + (score c (D k))⁻¹) atTop (𝓝 0)`. -/
public theorem microscopicWindowPeer_paired_koebe_density_bound
    {c : ℂ} (hrb : c ∈ remainingBoundary) (hpeer : HasFixedScalePeer c)
    (hzd : ZeroAttractingDensity c) :
    ∃ (U D : ℕ → ↑components),
      Tendsto (fun k => dist c (central (U k)).val) atTop (𝓝 0) ∧
      (∀ᶠ k in atTop,
        let d : ℝ := dist c (central (U k)).val
        (score c (U k))⁻¹ + (score c (D k))⁻¹ ≤
          256 * (volume.real (attracting ∩ ball c (2 * d)) / (π * (2 * d) ^ 2))) ∧
      Tendsto (fun k => (score c (U k))⁻¹ + (score c (D k))⁻¹) atTop (𝓝 0) := by
  obtain ⟨U, D, r, _hwin, _hrjac, _harea, hscore, hvol_dist, _hatom, _hrtot, hD_pack, hdist⟩ := hpeer
  have hinf0 : Metric.infDist c Mᶜ = 0 := by
    have hcl : c ∈ closure Mᶜ := by
      rw [closure_compl]
      exact hrb.1.2
    exact Metric.infDist_zero_of_mem_closure hcl
  rw [hinf0] at hdist
  have hd_pos : ∀ᶠ k in atTop, 0 < dist c (central (U k)).val := by
    filter_upwards [hscore.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < 3 * π / 2))] with k hk
    have hne : dist c (central (U k)).val ≠ 0 := by
      intro h0
      rw [h0, sq, mul_zero, div_zero] at hk
      exact lt_irrefl 0 hk
    exact lt_of_le_of_ne dist_nonneg hne.symm
  have hscU_atTop : Tendsto (fun k => score c (U k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let B' : ℝ := max B 1
    have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have h1 := hscore.eventually (lt_mem_nhds (by linarith [Real.pi_pos] : π < 3 * π / 2))
    have h2 := hvol_dist.eventually (gt_mem_nhds (by positivity : 0 < π / B'))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((h1.and h2).and hd_pos)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨⟨hs, hv⟩, _hd⟩ := hN k hk
    have hmul : score c (U k) * (volume.real (U k).val / dist c (central (U k)).val ^ 2) =
        score c (U k) * volume.real (U k).val / dist c (central (U k)).val ^ 2 := by ring
    have hlt : π < score c (U k) * (π / B') := by
      have hsc_nn : 0 ≤ score c (U k) := by
        change 0 ≤ (dist c (central (U k)).val * jac (U k)) ^ 2
        positivity
      calc π < score c (U k) * volume.real (U k).val / dist c (central (U k)).val ^ 2 := hs
        _ = score c (U k) * (volume.real (U k).val / dist c (central (U k)).val ^ 2) := hmul.symm
        _ ≤ score c (U k) * (π / B') := mul_le_mul_of_nonneg_left hv.le hsc_nn
    have hB'_lt : B' < score c (U k) := by
      have hpi : 0 < π := Real.pi_pos
      have h1' : π * B' < score c (U k) * π := by
        have := mul_lt_mul_of_pos_right hlt hB'_pos
        have hrew : score c (U k) * (π / B') * B' = score c (U k) * π := by
          field_simp [hB'_pos.ne']
        linarith
      exact lt_of_mul_lt_mul_right (by linarith) hpi.le
    exact (le_max_left B 1).trans hB'_lt.le
  have hd_jac_atTop : Tendsto (fun k => dist c (central (U k)).val * jac (U k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hscU_atTop.eventually (eventually_ge_atTop ((max B 0) ^ 2)))
    refine ⟨N, fun k hk => ?_⟩
    have hsq : (max B 0) ^ 2 ≤ (dist c (central (U k)).val * jac (U k)) ^ 2 := hN k hk
    have hnn : 0 ≤ dist c (central (U k)).val * jac (U k) := mul_nonneg dist_nonneg (jac_pos (U k)).le
    have hle : max B 0 ≤ dist c (central (U k)).val * jac (U k) := by nlinarith [le_max_right B 0]
    exact (le_max_left B 0).trans hle
  have hev_bd : ∀ᶠ k in atTop,
      let d : ℝ := dist c (central (U k)).val
      (score c (U k))⁻¹ + (score c (D k))⁻¹ ≤
        256 * (volume.real (attracting ∩ ball c (2 * d)) / (π * (2 * d) ^ 2)) := by
    have hbig : ∀ᶠ k in atTop, 4 * (Double.cost + 1) + 4 < dist c (central (U k)).val * jac (U k) :=
      hd_jac_atTop.eventually (eventually_gt_atTop (4 * (Double.cost + 1) + 4))
    filter_upwards [hd_pos, hD_pack, hbig] with k hd hDk hlg
    dsimp only
    set d := dist c (central (U k)).val
    have hjacU : 0 < jac (U k) := jac_pos (U k)
    have hjacD : 0 < jac (D k) := jac_pos (D k)
    have hDU_lt : dist (central (D k)).val (central (U k)).val < d / 4 := by
      have h1 : dist (central (D k)).val (central (U k)).val * jac (U k) < (d / 4) * jac (U k) := by
        linarith [hDk.2.2.1]
      exact lt_of_mul_lt_mul_right h1 hjacU.le
    have hdD_lo : d / 2 ≤ dist c (central (D k)).val := by
      have htri := dist_triangle c (central (D k)).val (central (U k)).val
      linarith
    have hdD_hi : dist c (central (D k)).val ≤ 5 * d / 4 := by
      have htri := dist_triangle c (central (U k)).val (central (D k)).val
      rw [dist_comm (central (U k)).val (central (D k)).val] at htri
      linarith
    have hradU : 1 / (4 * jac (U k)) < d / 4 := by
      rw [div_lt_iff₀ (by positivity : 0 < 4 * jac (U k))]
      have hcost : 0 < Double.cost + 1 := by linarith [hDk.2.1.trans_lt hDk.2.2.1]
      linarith
    have hne : D k ≠ U k := by
      intro heq
      have hp := hDk.1
      rw [heq] at hp
      have := period_pos (U k)
      omega
    have hradD : 1 / (4 * jac (D k)) < d / 4 := by
      have hsep := (distinct_components_center_separation hne).1
      have h1 : 1 / (4 * jac (D k)) < dist (central (D k)).val (central (U k)).val := by
        have : 0 < 1 / (4 * jac (U k)) := div_pos one_pos (by linarith)
        linarith
      exact h1.trans hDU_lt
    have hBU_sub : ball (central (U k)).val (1 / (4 * jac (U k))) ⊆ attracting ∩ ball c (2 * d) := by
      intro z hz
      refine ⟨?_, ?_⟩
      · rw [← components_cover]
        exact Set.mem_iUnion.mpr ⟨U k, (center_estimate (U k)).1 hz⟩
      · rw [Metric.mem_ball, dist_comm]
        have htri := dist_triangle c (central (U k)).val z
        have hz' : dist (central (U k)).val z < 1 / (4 * jac (U k)) := by
          rw [dist_comm]; exact Metric.mem_ball.mp hz
        linarith
    have hBD_sub : ball (central (D k)).val (1 / (4 * jac (D k))) ⊆ attracting ∩ ball c (2 * d) := by
      intro z hz
      refine ⟨?_, ?_⟩
      · rw [← components_cover]
        exact Set.mem_iUnion.mpr ⟨D k, (center_estimate (D k)).1 hz⟩
      · rw [Metric.mem_ball, dist_comm]
        have htri := dist_triangle c (central (D k)).val z
        have hz' : dist (central (D k)).val z < 1 / (4 * jac (D k)) := by
          rw [dist_comm]; exact Metric.mem_ball.mp hz
        linarith
    have hdisj : Disjoint
        (ball (central (U k)).val (1 / (4 * jac (U k))))
        (ball (central (D k)).val (1 / (4 * jac (D k)))) :=
      (components_disjoint (U k).property (D k).property (fun e => hne (Subtype.ext e.symm))).mono
        (center_estimate (U k)).1 (center_estimate (D k)).1
    have hvol_sum :
        volume.real (ball (central (U k)).val (1 / (4 * jac (U k)))) +
        volume.real (ball (central (D k)).val (1 / (4 * jac (D k)))) ≤
        volume.real (attracting ∩ ball c (2 * d)) := by
      have hfin_target : volume (attracting ∩ ball c (2 * d)) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
      have henn :
          volume (ball (central (U k)).val (1 / (4 * jac (U k)))) +
          volume (ball (central (D k)).val (1 / (4 * jac (D k)))) ≤
          volume (attracting ∩ ball c (2 * d)) := by
        rw [← measure_union hdisj measurableSet_ball]
        exact measure_mono (Set.union_subset hBU_sub hBD_sub)
      have hreal := ENNReal.toReal_mono hfin_target henn
      rw [ENNReal.toReal_add measure_ball_lt_top.ne measure_ball_lt_top.ne] at hreal
      simpa [measureReal_def] using hreal
    have hvolU : volume.real (ball (central (U k)).val (1 / (4 * jac (U k)))) =
        (π / 16) * (jac (U k))⁻¹ ^ 2 := by
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
      field_simp [hjacU.ne']
      ring
    have hvolD : volume.real (ball (central (D k)).val (1 / (4 * jac (D k)))) =
        (π / 16) * (jac (D k))⁻¹ ^ 2 := by
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
      field_simp [hjacD.ne']
      ring
    rw [hvolU, hvolD] at hvol_sum
    have hscU_eq : (score c (U k))⁻¹ = (jac (U k))⁻¹ ^ 2 / d ^ 2 := by
      change ((d * jac (U k)) ^ 2)⁻¹ = _
      field_simp [hd.ne', hjacU.ne']
    have hscD_le : (score c (D k))⁻¹ ≤ 4 * ((jac (D k))⁻¹ ^ 2 / d ^ 2) := by
      change ((dist c (central (D k)).val * jac (D k)) ^ 2)⁻¹ ≤ _
      have h1 : (d / 2 * jac (D k)) ^ 2 ≤ (dist c (central (D k)).val * jac (D k)) ^ 2 := by gcongr
      have h2 := inv_anti₀ (by positivity) h1
      have hrew : ((d / 2 * jac (D k)) ^ 2)⁻¹ = 4 * ((jac (D k))⁻¹ ^ 2 / d ^ 2) := by
        field_simp [hd.ne', hjacD.ne']
        ring
      linarith
    have hpi : 0 < π := Real.pi_pos
    have hsum_inv : (score c (U k))⁻¹ + (score c (D k))⁻¹ ≤
        4 * ((jac (U k))⁻¹ ^ 2 / d ^ 2 + (jac (D k))⁻¹ ^ 2 / d ^ 2) := by
      have hnn : 0 ≤ (jac (U k))⁻¹ ^ 2 / d ^ 2 := by positivity
      linarith
    have hrhs_eq : 256 * (volume.real (attracting ∩ ball c (2 * d)) / (π * (2 * d) ^ 2)) =
        (64 / (π * d ^ 2)) * volume.real (attracting ∩ ball c (2 * d)) := by
      field_simp [hpi.ne', hd.ne']
      ring
    rw [hrhs_eq]
    have hmul := mul_le_mul_of_nonneg_left hvol_sum (by positivity : 0 ≤ 64 / (π * d ^ 2))
    have hlhs_eq : (64 / (π * d ^ 2)) * ((π / 16) * (jac (U k))⁻¹ ^ 2 + (π / 16) * (jac (D k))⁻¹ ^ 2) =
        4 * ((jac (U k))⁻¹ ^ 2 / d ^ 2 + (jac (D k))⁻¹ ^ 2 / d ^ 2) := by
      field_simp [hpi.ne', hd.ne']
      ring
    linarith
  have h2d_tendsto : Tendsto (fun k => 2 * dist c (central (U k)).val) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hd_pos.mono fun k hk => by exact mul_pos (by norm_num) hk⟩
    simpa using hdist.const_mul (2 : ℝ)
  have hdens_zero : Tendsto (fun k =>
      256 * (volume.real (attracting ∩ ball c (2 * dist c (central (U k)).val)) /
        (π * (2 * dist c (central (U k)).val) ^ 2))) atTop (𝓝 0) := by
    simpa using (hzd.comp h2d_tendsto).const_mul (256 : ℝ)
  have hsum_zero : Tendsto (fun k => (score c (U k))⁻¹ + (score c (D k))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ hev_bd hdens_zero
    exact Eventually.of_forall fun k => add_nonneg
      (inv_nonneg.mpr (sq_nonneg _))
      (inv_nonneg.mpr (sq_nonneg _))
  exact ⟨U, D, hdist, hev_bd, hsum_zero⟩

/-- Original Theorem 5 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):
Equips Cell 1 with `ZeroFreeCauchyMacroWindow c` and Cell 2 with `ZeroAttractingDensity c`,
preserving exact `↔` equivalence with `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_cauchy_perturb_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c ∧
        ZeroFreeCauchyMacroWindow c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_window_shell_cells]
  have hcell1 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c ∧
        ZeroFreeCauchyMacroWindow c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrb, hpeer, hmac, hth⟩
      exact ⟨hinf, hrb, hpeer, hmac, hth,
        macroscopicWindowPeer_zero_free_cauchy_and_signed_prefix_bound
          hinf.exceptional_mem hth hmac⟩
    · rintro ⟨hinf, hrb, hpeer, hmac, hth, _⟩
      exact ⟨hinf, hrb, hpeer, hmac, hth⟩
  have hcell2_iff :
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c} = 0 := by
    constructor
    · intro h0
      refine measure_mono_null (fun c hc => ?_) h0
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · intro h0
      have hsub :
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
            HasFixedScalePeer c ∧ MicroscopicWindowPeer c} ⊆
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
            HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c} ∪
          {c : ℂ | Renorm.InfiniteReturns c ∧ ¬ZeroAttractingDensity c} := by
        rintro c ⟨hinf, hrb, hpeer, hmic⟩
        by_cases hzd : ZeroAttractingDensity c
        · left; exact ⟨hinf, hrb, hpeer, hmic, hzd⟩
        · right; exact ⟨hinf, hzd⟩
      exact measure_mono_null hsub (measure_union_null h0 ae_zero_attracting_density_of_exceptional.2)
  rw [hcell1, hcell2_iff]

end

end MandelbrotArea.QuadTransferKoebeCauchyHarnackPeerBridge
