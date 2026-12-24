module

public import MandelbrotArea.QuadTransferKoebeDensityNullBridge
public import MandelbrotArea.PerturbLimit
public import MandelbrotArea.SurgeryThresholdThick
public import MandelbrotArea.CubicLocation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 132: Perturbation-Limit Baby-Mandelbrot Rigidity, Threshold-Location Exclusion, and Multi-Scale Disjoint Shell Packing

Building directly on Pass 131 (`QuadTransferKoebeDensityNullBridge.lean`), we sharpen both
Front A (`HasFixedScalePeer`) and Front B (`VanishingL2DyadicKoebeChain`):

1. **Original Theorem 1 (`hasFixedScalePeer_perturb_limit_and_period_atTop`):**
   On EVERY `HasFixedScalePeer c` (both on `remainingBoundary` and on `Periods.hidden`),
   there exist witnessing sequences `U, D, r` with `jac (U k) → ∞`, `period (U k) → ∞`,
   `r k → 0`, `Perturbation.totalError (U k) → 0`, `Perturbation.atomError (U k) → 0`, and
   `Perturbation.localTotal (U k) → -2 * (volume.real attracting : ℂ)`.

2. **Original Theorem 2 (`hasFixedScalePeer_macroscopicWindow_threshold_and_cubic_bound`):**
   At every `c ∈ exceptional` with `ThickAt exceptional c` and `MacroscopicWindowPeer c`,
   `Surgery.Threshold.lower` and `CubicLocation.no_either` force infinitely many shrinking disks
   `ball c (2 * r k)` on which `1 ≤ Surgery.Threshold.fee i * ‖dyn x i‖`, `¬DeepPoint x i`, and
   `(2 * r k) * ‖deriv (critical i) c‖ ≤ 2 * (logPrice c i + logPrice c (i + 1)) * ‖critical i c‖`
   for all `914 * (i + 1) ≤ period (U k) - 1`.

3. **Original Theorem 3 (`vanishingL2_dyadic_score_harmonic_and_annulus_packing`):**
   For every strictly period-descending Koebe chain `V : Fin (m + 1) → ↑components` in the dyadic
   annulus `r / 2 ≤ dist c (central (V i)) ≤ 2 * r` with `r / (2 * C₀) ≤ ∑ (jac V_i)⁻¹`:
   - `1 / (4 * C₀) ≤ ∑ i, (Real.sqrt (score c (V i.castSucc)))⁻¹`,
   - `∑ i, (score c (V i.castSucc))⁻¹ ≤ 2304 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2))`,
   - `∀ i, 1 ≤ 2304 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) * score c (V i.castSucc)`,
   - whenever `576 * density_attr(c, 6 * r) < 1 / 16`, every Koebe ball `B_i` lies strictly in the
     open annulus `{z : ℂ | r / 4 < dist c z ∧ dist c z < 3 * r}`.

4. **Original Theorem 4 (`vanishingL2_dyadic_multiscale_disjoint_shells`):**
   On every `VanishingL2DyadicKoebeChain c`, along the geometric scales `r n = r₀ * 16⁻¹ ^ n`,
   the open annuli `A n = {z | r n / 4 < dist c z ∧ dist c z < 3 * r n}` are pairwise disjoint,
   each `A n` contains a strictly period-descending Koebe chain `(m n, V n)` with
   `∑ (score c (V n i))⁻¹ → 0`, `∑ (√(score c (V n i)))⁻¹ ≥ 1 / (4 * C₀)`, `m n → ∞`, and
   exact weighted multi-scale shell packing
   `∑ j < N, (16⁻¹ ^ j) ^ 2 * ∑ i, ((jac (V (k + j) i))⁻¹ / r (k + j)) ^ 2 ≤ 144 * density_attr(c, 3 * r k)`.

5. **Original Theorem 5 (`positiveHarmonicScoreChain_null_and_fourfold_multiscale_cells`):**
   Unconditionally eliminates `PositiveHarmonicScoreChain` to measure zero on `InfiniteReturns`
   and upgrades the 4-cell `volume {InfiniteReturns} = 0` equivalence.
-/

namespace MandelbrotArea.QuadTransferKoebeMultiScalePerturbBridge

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

/-- Macroscopic-window peer regime: `c` lies inside the inner half of the `Shape.Window` disk
`ball (central (U k)) (8 * r k)` infinitely often, with `r k → 0` and `period (U k) → ∞`. -/
@[expose] public def MacroscopicWindowPeer (c : ℂ) : Prop :=
  ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
    (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun k => period (U k)) atTop atTop ∧
    ∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val < 4 * r k

/-- Positive harmonic-score chain regime at arbitrarily small scales around `c`. -/
@[expose] public def PositiveHarmonicScoreChain (c : ℂ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (r : ℝ) (m : ℕ) (V : Fin (m + 1) → ↑components),
      0 < r ∧ r < δ ∧ 1 ≤ m ∧
      (∀ i : Fin (m + 1), r / 2 ≤ dist c (central (V i)).val ∧ dist c (central (V i)).val ≤ 2 * r) ∧
      (∀ i : Fin m, period (V i.succ) < period (V i.castSucc)) ∧
      (∀ i : Fin m,
        1 / 4 ≤ dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc)) ∧
      η ≤ ∑ i : Fin m, (score c (V i.castSucc))⁻¹

/-- Multi-scale geometric shell crowding with vanishing harmonic score sum and diverging chain length. -/
@[expose] public def MultiScaleShellCrowd (c : ℂ) : Prop :=
  ∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
    ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
      let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
      (∀ n, 1 ≤ m n) ∧
      (∀ n (i : Fin (m n)),
        ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
          attracting ∩ {z : ℂ | r n / 4 < dist c z ∧ dist c z < 3 * r n}) ∧
      (∀ n, 1 / (4 * C₀) ≤ ∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹) ∧
      Tendsto (fun n => ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n => (m n : ℝ)) atTop atTop

/-- Original Theorem 1 (Front A — Pointwise Perturbation-Limit Baby-Mandelbrot Rigidity &
Period Divergence on `HasFixedScalePeer c`):
On every `HasFixedScalePeer c`, there exist witnessing sequences `U, D, r` with
`jac (U k) → ∞`, `period (U k) → ∞`, `r k → 0`, `totalError (U k) → 0`, `atomError (U k) → 0`,
and `localTotal (U k) → -2 * (volume.real attracting : ℂ)`. -/
public theorem hasFixedScalePeer_perturb_limit_and_period_atTop
    {c : ℂ} (hpeer : HasFixedScalePeer c) :
    ∃ (U D : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
      Tendsto (fun k => jac (U k)) atTop atTop ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => Perturbation.totalError (U k)) atTop (𝓝 0) ∧
      Tendsto (fun k => Perturbation.atomError (U k)) atTop (𝓝 0) ∧
      Tendsto (fun k => Perturbation.localTotal (U k)) atTop
        (𝓝 (-2 * (volume.real attracting : ℂ))) ∧
      (∀ᶠ k in atTop,
        period (D k) = 2 * period (U k) ∧
        1 / 4 ≤ dist (central (D k)).val (central (U k)).val * jac (U k) ∧
        dist (central (D k)).val (central (U k)).val * jac (U k) < Double.cost + 1) := by
  obtain ⟨U, D, r, hwin, hrjac, hjac, hr0, hD⟩ :=
    hasFixedScalePeer_window_radius_tendsto_zero hpeer
  have hper_atTop : Tendsto (fun k => period (U k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    have hfin : {H : ↑components | period H ≤ N}.Finite := Ramified.finite N
    let S : Finset ↑components := hfin.toFinset
    let B : ℝ := (∑ H ∈ S, jac H) + 1
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hjac.eventually (eventually_gt_atTop B))
    refine ⟨K, fun k hk => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : U k ∈ S := hfin.mem_toFinset.mpr hlt.le
    have hle : jac (U k) ≤ ∑ H ∈ S, jac H :=
      Finset.single_le_sum (f := fun H => jac H) (fun H _ => (jac_pos H).le) hmem
    have hgt : B < jac (U k) := hK k hk
    linarith
  have htot : Tendsto (fun k => Perturbation.totalError (U k)) atTop (𝓝 0) :=
    Perturbation.exact_limit hwin hrjac
  have hunw := Perturbation.unweighted hwin hrjac
  have hatom : Tendsto (fun k => Perturbation.atomError (U k)) atTop (𝓝 0) := hunw.1
  have hloc : Tendsto (fun k => Perturbation.localTotal (U k)) atTop
      (𝓝 (-2 * (volume.real attracting : ℂ))) := by
    have h : Tendsto (fun k => Perturbation.localTotal (U k)) atTop (𝓝 Shape.radialTotal) := hunw.2
    rwa [Shape.radial_eq] at h
  exact ⟨U, D, r, hwin, hrjac, hjac, hper_atTop, hr0, htot, hatom, hloc, hD⟩

/-- Original Theorem 2 (Front A — Uniform Threshold & Cubic-Location Derivative Exclusion on
`MacroscopicWindowPeer` at `ThickAt exceptional` points):
At every `c ∈ exceptional` with `ThickAt exceptional c` and `MacroscopicWindowPeer c`,
there exist `U : ℕ → ↑components` and `r : ℕ → ℝ` with `r k → 0`, `period (U k) → ∞`, and
infinitely many `k` such that `Schottky.clear c (4 * r k) (period (U k) - 1)` holds, every
`x ∈ ball c (2 * r k)` avoids `DeepPoint x i` and satisfies `1 ≤ fee i * ‖dyn x i‖` for
`914 * i ≤ period (U k) - 1`, and `CubicLocation.no_either` bounds `‖deriv (critical i) c‖`
for all `914 * (i + 1) ≤ period (U k) - 1`. -/
public theorem hasFixedScalePeer_macroscopicWindow_threshold_and_cubic_bound
    {c : ℂ} (hcex : c ∈ exceptional) (hthick : ThickAt exceptional c)
    (hmac : MacroscopicWindowPeer c) :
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
            2 * (logPrice c i + logPrice c (i + 1)) * ‖critical i c‖) := by
  obtain ⟨U, r, hwin, hr0, hper, hfreq⟩ := hmac
  obtain ⟨δ, hδ, hlow⟩ := Surgery.Threshold.lower hthick (fun _ hy => hy.2)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hr_small : ∀ᶠ k in atTop, 4 * r k ≤ δ := by
    have h4 : Tendsto (fun k => 4 * r k) atTop (𝓝 0) := by
      simpa using hr0.const_mul 4
    exact h4.eventually (Iic_mem_nhds hδ)
  refine ⟨U, r, hr0, hper, ?_⟩
  refine ((hfreq.and_eventually hwin).and_eventually hr_small).mono ?_
  rintro k ⟨⟨⟨hrpos, hdist⟩, hwk⟩, h4le⟩
  have hcl : Schottky.clear c (4 * r k) (period (U k) - 1) := by
    intro t ht i hi
    have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
      rw [Metric.mem_ball] at ht ⊢
      have htri := dist_triangle t c (central (U k)).val
      linarith
    exact hwk.free t ht_in i hi
  have hball_ok : ∀ x ∈ ball c (2 * r k), ∀ i : ℕ, 914 * i ≤ period (U k) - 1 →
      1 ≤ Surgery.Threshold.fee i * ‖dyn x i‖ ∧ ¬DeepPoint x i := by
    intro x hx i hi
    have hx_le : dist c x ≤ (1 / 2 : ℝ) * (4 * r k) := by
      rw [Metric.mem_ball, dist_comm] at hx
      linarith
    have hi_le : i ≤ period (U k) - 1 := by omega
    have hres := hlow (by positivity : 0 < 4 * r k) h4le hcl hx_le i hi_le
    exact ⟨hres.1, hres.2 hi⟩
  have hderiv : ∀ i : ℕ, 914 * (i + 1) ≤ period (U k) - 1 →
      (2 * r k) * ‖deriv (critical i) c‖ ≤
        2 * (logPrice c i + logPrice c (i + 1)) * ‖critical i c‖ := by
    intro i hi
    have hi0 : 914 * i ≤ period (U k) - 1 := by omega
    exact Visits.no_either hcex.2 (by positivity : 0 < 2 * r k)
      (fun x hx => (hball_ok x hx i hi0).2)
      (fun x hx => (hball_ok x hx (i + 1) hi).2)
  exact ⟨hrpos, hcl, hball_ok, hderiv⟩

/-- Original Theorem 3 (Front B — Harmonic Score `ℓ¹`-vs-`ℓ²` Gap & Strict Annular Confinement):
For every strictly period-descending Koebe chain `V : Fin (m + 1) → ↑components` in
`r / 2 ≤ dist c (central (V i)) ≤ 2 * r` with `1 / 4 ≤ dist(V_{i+1}, V_i) * jac(V_i)`:
- `∑ i, (score c (V i.castSucc))⁻¹ ≤ 2304 * density_attr(c, 6 * r)`,
- `∀ i, 1 ≤ 2304 * density_attr(c, 6 * r) * score c (V i.castSucc)`,
- if `r / (2 * C₀) ≤ ∑ i, (jac (V i.castSucc))⁻¹` with `1 ≤ C₀`, then
  `1 / (4 * C₀) ≤ ∑ i, (Real.sqrt (score c (V i.castSucc)))⁻¹`,
- if `576 * density_attr(c, 6 * r) < 1 / 16`, then every Koebe ball `B_i` lies strictly inside
  the open annulus `{z : ℂ | r / 4 < dist c z ∧ dist c z < 3 * r}`. -/
public theorem vanishingL2_dyadic_score_harmonic_and_annulus_packing
    {c : ℂ} {r : ℝ} (hr : 0 < r) {m : ℕ} (V : Fin (m + 1) → ↑components)
    (hann : ∀ i : Fin (m + 1), r / 2 ≤ dist c (central (V i)).val ∧ dist c (central (V i)).val ≤ 2 * r)
    (hper : ∀ i : Fin m, period (V i.succ) < period (V i.castSucc))
    (hsep : ∀ i : Fin m,
      1 / 4 ≤ dist (central (V i.succ)).val (central (V i.castSucc)).val * jac (V i.castSucc)) :
    ∑ i : Fin m, (score c (V i.castSucc))⁻¹ ≤
      2304 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) ∧
    (∀ i : Fin m, 1 ≤
      2304 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) *
        score c (V i.castSucc)) ∧
    (∀ {C₀ : ℝ}, 1 ≤ C₀ → r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹ →
      1 / (4 * C₀) ≤ ∑ i : Fin m, (Real.sqrt (score c (V i.castSucc)))⁻¹) ∧
    (576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) < 1 / 16 →
      ∀ i : Fin m,
        ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc))) ⊆
          attracting ∩ {z : ℂ | r / 4 < dist c z ∧ dist c z < 3 * r}) := by
  have hpack := dyadic_koebe_chain_l2_and_length_density_bound hr V
    (fun i => (hann i).2) hper hsep
  have hl2 := hpack.2.2.1
  have hterm := hpack.2.2.2.1
  have hsc_inv_le : ∀ i : Fin m, (score c (V i.castSucc))⁻¹ ≤ 4 * ((jac (V i.castSucc))⁻¹ / r) ^ 2 := by
    intro i
    have hd_lo : r / 2 ≤ dist c (central (V i.castSucc)).val := (hann i.castSucc).1
    have hd_pos : 0 < dist c (central (V i.castSucc)).val := by linarith
    have hjac_pos : 0 < jac (V i.castSucc) := jac_pos (V i.castSucc)
    have hsc_eq : score c (V i.castSucc) = (dist c (central (V i.castSucc)).val * jac (V i.castSucc)) ^ 2 := rfl
    rw [hsc_eq]
    have hmul_lo : (r / 2 * jac (V i.castSucc)) ^ 2 ≤
        (dist c (central (V i.castSucc)).val * jac (V i.castSucc)) ^ 2 := by
      gcongr
    have hinv_le : ((dist c (central (V i.castSucc)).val * jac (V i.castSucc)) ^ 2)⁻¹ ≤
        ((r / 2 * jac (V i.castSucc)) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hmul_lo
    have hrew : ((r / 2 * jac (V i.castSucc)) ^ 2)⁻¹ = 4 * ((jac (V i.castSucc))⁻¹ / r) ^ 2 := by
      field_simp [hr.ne', hjac_pos.ne']
      ring
    linarith
  have hharm : ∑ i : Fin m, (score c (V i.castSucc))⁻¹ ≤
      2304 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) := by
    calc ∑ i : Fin m, (score c (V i.castSucc))⁻¹
        ≤ ∑ i : Fin m, 4 * ((jac (V i.castSucc))⁻¹ / r) ^ 2 :=
          Finset.sum_le_sum fun i _ => hsc_inv_le i
      _ = 4 * ∑ i : Fin m, ((jac (V i.castSucc))⁻¹ / r) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ 4 * (576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2))) :=
          mul_le_mul_of_nonneg_left hl2 (by norm_num)
      _ = 2304 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) := by ring
  have hmin : ∀ i : Fin m, 1 ≤
      2304 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) *
        score c (V i.castSucc) := by
    intro i
    have hd_pos : 0 < dist c (central (V i.castSucc)).val := by linarith [(hann i.castSucc).1]
    have hjac_pos : 0 < jac (V i.castSucc) := jac_pos (V i.castSucc)
    have hsc_pos : 0 < score c (V i.castSucc) := by
      change 0 < (dist c (central (V i.castSucc)).val * jac (V i.castSucc)) ^ 2
      positivity
    have hsingle : (score c (V i.castSucc))⁻¹ ≤
        2304 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) :=
      (Finset.single_le_sum (f := fun j : Fin m => (score c (V j.castSucc))⁻¹)
        (fun j _ => inv_nonneg.mpr (by
          change 0 ≤ (dist c (central (V j.castSucc)).val * jac (V j.castSucc)) ^ 2
          positivity)) (Finset.mem_univ i)).trans hharm
    have hmul := mul_le_mul_of_nonneg_right hsingle hsc_pos.le
    rwa [inv_mul_cancel₀ hsc_pos.ne'] at hmul
  have hl1 : ∀ {C₀ : ℝ}, 1 ≤ C₀ → r / (2 * C₀) ≤ ∑ i : Fin m, (jac (V i.castSucc))⁻¹ →
      1 / (4 * C₀) ≤ ∑ i : Fin m, (Real.sqrt (score c (V i.castSucc)))⁻¹ := by
    intro C₀ hC₀ hsum
    have hterm_ge : ∀ i : Fin m, (jac (V i.castSucc))⁻¹ / (2 * r) ≤
        (Real.sqrt (score c (V i.castSucc)))⁻¹ := by
      intro i
      have hd_nn : 0 ≤ dist c (central (V i.castSucc)).val := dist_nonneg
      have hjac_pos : 0 < jac (V i.castSucc) := jac_pos (V i.castSucc)
      have hsqrt : Real.sqrt (score c (V i.castSucc)) =
          dist c (central (V i.castSucc)).val * jac (V i.castSucc) := by
        change Real.sqrt ((dist c (central (V i.castSucc)).val * jac (V i.castSucc)) ^ 2) = _
        exact Real.sqrt_sq (mul_nonneg hd_nn hjac_pos.le)
      rw [hsqrt]
      have hd_pos : 0 < dist c (central (V i.castSucc)).val := by linarith [(hann i.castSucc).1]
      have hle : dist c (central (V i.castSucc)).val * jac (V i.castSucc) ≤ 2 * r * jac (V i.castSucc) :=
        mul_le_mul_of_nonneg_right (hann i.castSucc).2 hjac_pos.le
      have hinv := inv_anti₀ (mul_pos hd_pos hjac_pos) hle
      have hrew : (2 * r * jac (V i.castSucc))⁻¹ = (jac (V i.castSucc))⁻¹ / (2 * r) := by
        field_simp [hr.ne', hjac_pos.ne']
      linarith
    have hsum_ge : (∑ i : Fin m, (jac (V i.castSucc))⁻¹) / (2 * r) ≤
        ∑ i : Fin m, (Real.sqrt (score c (V i.castSucc)))⁻¹ := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => hterm_ge i
    have h1 : 1 / (4 * C₀) ≤ (∑ i : Fin m, (jac (V i.castSucc))⁻¹) / (2 * r) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * r)]
      have hrew : 1 / (4 * C₀) * (2 * r) = r / (2 * C₀) := by ring
      linarith
    exact h1.trans hsum_ge
  have hann_conf : 576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) < 1 / 16 →
      ∀ i : Fin m,
        ball (central (V i.castSucc)).val (1 / (4 * jac (V i.castSucc))) ⊆
          attracting ∩ {z : ℂ | r / 4 < dist c z ∧ dist c z < 3 * r} := by
    intro hsmall i z hz
    have hz_attr : z ∈ attracting := (hpack.1 i hz).1
    have hjac_pos : 0 < jac (V i.castSucc) := jac_pos (V i.castSucc)
    have hsq_lt : ((jac (V i.castSucc))⁻¹ / r) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      have h1 := hterm i
      linarith
    have hratio_lt : (jac (V i.castSucc))⁻¹ / r < 1 / 4 := by
      have hnn : 0 ≤ (jac (V i.castSucc))⁻¹ / r := by positivity
      nlinarith
    have hrad_lt : 1 / (4 * jac (V i.castSucc)) < r / 16 := by
      have h1 : (jac (V i.castSucc))⁻¹ < r / 4 := by
        have := (div_lt_iff₀ hr).mp hratio_lt
        linarith
      have hrew : 1 / (4 * jac (V i.castSucc)) = (jac (V i.castSucc))⁻¹ / 4 := by
        field_simp [hjac_pos.ne']
      linarith
    have hz_dist : dist (central (V i.castSucc)).val z < r / 16 := by
      rw [Metric.mem_ball, dist_comm] at hz
      linarith
    have hlo : r / 4 < dist c z := by
      have htri := dist_triangle c z (central (V i.castSucc)).val
      rw [dist_comm z (central (V i.castSucc)).val] at htri
      linarith [(hann i.castSucc).1]
    have hhi : dist c z < 3 * r := by
      have htri := dist_triangle c (central (V i.castSucc)).val z
      linarith [(hann i.castSucc).2]
    exact ⟨hz_attr, hlo, hhi⟩
  exact ⟨hharm, hmin, hl1, hann_conf⟩

/-- Original Theorem 4 (Front B — Multi-Scale Disjoint Geometric Shell Packing on
`VanishingL2DyadicKoebeChain c`):
Every `c` satisfying `VanishingL2DyadicKoebeChain c` admits `C₀ ≥ 1`, `r₀ > 0`, and
a sequence of strictly period-descending Koebe chains `(m n, V n)` at geometric scales
`r n = r₀ * 16⁻¹ ^ n` whose Koebe balls lie in pairwise-disjoint open annuli
`A n = {z | r n / 4 < dist c z ∧ dist c z < 3 * r n}`, with `∑ (score c (V n i))⁻¹ → 0`,
`∑ (√(score c (V n i)))⁻¹ ≥ 1 / (4 * C₀)`, `m n → ∞`, and exact weighted multi-scale
shell packing across all `k, N : ℕ`. -/
public theorem vanishingL2_dyadic_multiscale_disjoint_shells
    {c : ℂ} (hv : VanishingL2DyadicKoebeChain c) :
    MultiScaleShellCrowd c ∧
    ∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
      ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
        let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
        Pairwise (fun a b : ℕ =>
          Disjoint
            {z : ℂ | r a / 4 < dist c z ∧ dist c z < 3 * r a}
            {z : ℂ | r b / 4 < dist c z ∧ dist c z < 3 * r b}) ∧
        ∀ k N : ℕ,
          ∑ j ∈ Finset.range N, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
            (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2) ≤
            144 * (volume.real (attracting ∩ ball c (3 * r k)) / (π * (3 * r k) ^ 2)) := by
  obtain ⟨⟨C₀, hC₀, hdyad⟩, hzd, _hnp⟩ := hv
  obtain ⟨δ₁, hδ₁, hchain⟩ := hdyad 4 le_rfl
  have h6 : Tendsto (fun r : ℝ => 576 * (volume.real (attracting ∩ ball c (6 * r)) /
      (π * (6 * r) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have hmul6 : Tendsto (fun r : ℝ => (6 : ℝ) * r) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun r : ℝ => (6 : ℝ) * r) (𝓝[>] 0) (𝓝 ((6 : ℝ) * 0)) :=
          tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        rwa [mul_zero] at h0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos (by norm_num) hr
    simpa using (hzd.comp hmul6).const_mul 576
  have hev_small : ∀ᶠ r : ℝ in 𝓝[>] 0,
      576 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) < 1 / 16 :=
    h6.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_small
  obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := hev_small
  let r₀ : ℝ := min (δ₁ / 4) (δ₂ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
  have hr_pos : ∀ n, 0 < r n := fun n => by dsimp only [r]; positivity
  have hr_le : ∀ n, r n ≤ r₀ := fun n => by
    dsimp only [r]
    have hpow : ((16 : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    nlinarith
  have h2r_lt : ∀ n, 2 * r n < δ₁ := fun n => by
    have hle : r n ≤ δ₁ / 4 := (hr_le n).trans (min_le_left _ _)
    linarith
  have hr_lt_δ₂ : ∀ n, r n < δ₂ := fun n => by
    have hle : r n ≤ δ₂ / 2 := (hr_le n).trans (min_le_right _ _)
    linarith
  have hsmall_n : ∀ n,
      576 * (volume.real (attracting ∩ ball c (6 * r n)) / (π * (6 * r n) ^ 2)) < 1 / 16 := by
    intro n
    have hdist : dist (r n) (0 : ℝ) < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)]
      exact hr_lt_δ₂ n
    exact hδ₂_lt hdist (hr_pos n)
  have hex_n : ∀ n : ℕ, ∃ (mn : ℕ) (Vn : Fin (mn + 1) → ↑components),
      1 ≤ mn ∧
      (∀ i : Fin (mn + 1), r n / 2 ≤ dist c (central (Vn i)).val ∧ dist c (central (Vn i)).val ≤ 2 * r n) ∧
      (∀ i : Fin mn, period (Vn i.succ) < period (Vn i.castSucc)) ∧
      (∀ i : Fin mn,
        1 / 4 ≤ dist (central (Vn i.succ)).val (central (Vn i.castSucc)).val * jac (Vn i.castSucc)) ∧
      r n / (2 * C₀) ≤ ∑ i : Fin mn, (jac (Vn i.castSucc))⁻¹ := by
    intro n
    obtain ⟨mn, Vn, hm1, _hKm, hann, hper, hlock, _hjac, hsum, _hdiam, _harea⟩ :=
      hchain (r n) (hr_pos n) (h2r_lt n)
    exact ⟨mn, Vn, hm1, hann, hper, fun i => (hlock i).1, hsum⟩
  choose m V hm1 hann hper hsep hsum using hex_n
  have hr_tendsto : Tendsto r atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hr_pos⟩
    have hpow : Tendsto (fun n : ℕ => ((16 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa [r] using hpow.const_mul r₀
  have hdens6_zero : Tendsto (fun n : ℕ =>
      volume.real (attracting ∩ ball c (6 * r n)) / (π * (6 * r n) ^ 2)) atTop (𝓝 0) := by
    have hmul6 : Tendsto (fun n : ℕ => (6 : ℝ) * r n) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => mul_pos (by norm_num) (hr_pos n)⟩
      have h0 : Tendsto (fun n : ℕ => (6 : ℝ) * r n) atTop (𝓝 ((6 : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_nhdsWithin_iff.mp hr_tendsto).1
      rwa [mul_zero] at h0
    exact hzd.comp hmul6
  have hpack_n : ∀ n,
      (∀ i : Fin (m n),
        ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) ⊆
          attracting ∩ {z : ℂ | r n / 4 < dist c z ∧ dist c z < 3 * r n}) ∧
      (1 / (4 * C₀) ≤ ∑ i : Fin (m n), (Real.sqrt (score c (V n i.castSucc)))⁻¹) ∧
      (∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹ ≤
        2304 * (volume.real (attracting ∩ ball c (6 * r n)) / (π * (6 * r n) ^ 2))) := by
    intro n
    have h := vanishingL2_dyadic_score_harmonic_and_annulus_packing (hr_pos n) (V n)
      (hann n) (hper n) (hsep n)
    exact ⟨h.2.2.2 (hsmall_n n), h.2.2.1 hC₀ (hsum n), h.1⟩
  have hharm_zero : Tendsto (fun n => ∑ i : Fin (m n), (score c (V n i.castSucc))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => Finset.sum_nonneg fun i _ => inv_nonneg.mpr (by
      change 0 ≤ (dist c (central (V n i.castSucc)).val * jac (V n i.castSucc)) ^ 2
      positivity)) (fun n => (hpack_n n).2.2) ?_
    simpa using hdens6_zero.const_mul 2304
  have hm_atTop : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let B' : ℝ := max B 1
    have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hev := hdens6_zero.eventually (gt_mem_nhds (by positivity : 0 < 1 / (2304 * C₀ ^ 2 * B')))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn => ?_⟩
    have hlen := (dyadic_koebe_chain_l2_and_length_density_bound (hr_pos n) (V n)
      (fun i => (hann n i).2) (hper n) (hsep n)).2.2.2.2 hC₀ (hm1 n) (hsum n)
    have hlt : volume.real (attracting ∩ ball c (6 * r n)) / (π * (6 * r n) ^ 2) <
        1 / (2304 * C₀ ^ 2 * B') := hN n hn
    have h1 : 1 / (2304 * C₀ ^ 2 * (m n : ℝ)) < 1 / (2304 * C₀ ^ 2 * B') := hlen.trans_lt hlt
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hm1 n))
    rw [one_div_lt_one_div (by positivity) (by positivity)] at h1
    have hB'_le : B' < (m n : ℝ) := lt_of_mul_lt_mul_left h1 (by positivity : 0 ≤ 2304 * C₀ ^ 2)
    exact (le_max_left B 1).trans hB'_le.le
  have hdisj_ann : Pairwise (fun a b : ℕ =>
      Disjoint
        {z : ℂ | r a / 4 < dist c z ∧ dist c z < 3 * r a}
        {z : ℂ | r b / 4 < dist c z ∧ dist c z < 3 * r b}) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro z hza hzb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : r b ≤ r a / 16 := by
        have hsucc : a + 1 ≤ b := hlt
        have hpow : ((16 : ℝ)⁻¹) ^ b ≤ ((16 : ℝ)⁻¹) ^ (a + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hsucc
        have h1 : r b ≤ r (a + 1) := mul_le_mul_of_nonneg_left hpow hr₀_pos.le
        have h2 : r (a + 1) = r a / 16 := by
          dsimp only [r]
          rw [pow_succ]
          ring
        linarith
      linarith [hza.1, hzb.2, hr_pos a]
    · have hle : r a ≤ r b / 16 := by
        have hsucc : b + 1 ≤ a := hgt
        have hpow : ((16 : ℝ)⁻¹) ^ a ≤ ((16 : ℝ)⁻¹) ^ (b + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hsucc
        have h1 : r a ≤ r (b + 1) := mul_le_mul_of_nonneg_left hpow hr₀_pos.le
        have h2 : r (b + 1) = r b / 16 := by
          dsimp only [r]
          rw [pow_succ]
          ring
        linarith
      linarith [hzb.1, hza.2, hr_pos b]
  have hmulti : ∀ k N : ℕ,
      ∑ j ∈ Finset.range N, (((16 : ℝ)⁻¹) ^ j) ^ 2 *
        (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2) ≤
        144 * (volume.real (attracting ∩ ball c (3 * r k)) / (π * (3 * r k) ^ 2)) := by
    intro k N
    have hvol_shell : ∀ j : ℕ,
        (π / 16) * r (k + j) ^ 2 *
          (∑ i : Fin (m (k + j)), ((jac (V (k + j) i.castSucc))⁻¹ / r (k + j)) ^ 2) ≤
          volume.real (attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) := by
      intro j
      have hpair_j := (dyadic_koebe_chain_l2_and_length_density_bound (hr_pos (k + j)) (V (k + j))
        (fun i => (hann (k + j) i).2) (hper (k + j)) (hsep (k + j))).2.1
      have hsub_j := (hpack_n (k + j)).1
      have hB_meas : ∀ i : Fin (m (k + j)),
          MeasurableSet (ball (central (V (k + j) i.castSucc)).val
            (1 / (4 * jac (V (k + j) i.castSucc)))) := fun _ => measurableSet_ball
      have hU_sub : (⋃ i ∈ (Finset.univ : Finset (Fin (m (k + j)))),
          ball (central (V (k + j) i.castSucc)).val (1 / (4 * jac (V (k + j) i.castSucc)))) ⊆
            attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)} := by
        intro z hz
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hz
        obtain ⟨i, hi⟩ := hz
        exact hsub_j i hi
      have hsub_ball : attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)} ⊆
          ball c (3 * r (k + j)) := by
        intro z hz
        rw [Metric.mem_ball, dist_comm]
        exact hz.2.2
      have hfin_target : volume (attracting ∩
          {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub_ball)
      have henn : ∑ i : Fin (m (k + j)),
          volume (ball (central (V (k + j) i.castSucc)).val (1 / (4 * jac (V (k + j) i.castSucc)))) ≤
            volume (attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) := by
        rw [← measure_biUnion_finset (fun a _ b _ hab => hpair_j hab) (fun a _ => hB_meas a)]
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
            {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) := by
        intro j
        have hopen_ann : IsOpen {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)} :=
          (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
            (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
        exact attracting_open.measurableSet.inter hopen_ann.measurableSet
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
          volume (attracting ∩ {z : ℂ | r (k + j) / 4 < dist c z ∧ dist c z < 3 * r (k + j)}) ≠ ⊤ := by
        intro j _
        refine ne_top_of_le_ne_top (measure_ball_lt_top (x := c) (r := 3 * r (k + j))).ne
          (measure_mono fun z hz => ?_)
        rw [Metric.mem_ball, dist_comm]
        exact hz.2.2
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
        have hr_eq : r (k + j) = r k * ((16 : ℝ)⁻¹) ^ j := by
          dsimp only [r]
          rw [pow_add]
          ring
        rw [hr_eq]
        ring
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
  exact ⟨⟨C₀, r₀, hC₀, hr₀_pos, m, V, hm1, fun n => (hpack_n n).1, fun n => (hpack_n n).2.1,
    hharm_zero, hm_atTop⟩, C₀, r₀, hC₀, hr₀_pos, m, V, hdisj_ann, hmulti⟩

/-- Original Theorem 5 (Unconditional Measure-Zero Elimination of `PositiveHarmonicScoreChain`
and Upgraded 4-Cell Multi-Scale Equivalence for `volume {c | InfiniteReturns c} = 0`):
- `ZeroAttractingDensity c → ¬PositiveHarmonicScoreChain c`,
- `volume {c | Renorm.InfiniteReturns c ∧ PositiveHarmonicScoreChain c} = 0`,
- `volume {c | Renorm.InfiniteReturns c} = 0` iff the 4 cells vanish, with the
  `remainingBoundary` cascade cell sharpened to `VanishingL2DyadicKoebeChain ∧ MultiScaleShellCrowd ∧ ¬PositiveHarmonicScoreChain`. -/
public theorem positiveHarmonicScoreChain_null_and_fourfold_multiscale_cells :
    (∀ {c : ℂ}, ZeroAttractingDensity c → ¬PositiveHarmonicScoreChain c) ∧
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ PositiveHarmonicScoreChain c} = 0 ∧
    (volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧ ¬PositiveHarmonicScoreChain c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧ HasFixedScalePeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} = 0) := by
  have hneg : ∀ {c : ℂ}, ZeroAttractingDensity c → ¬PositiveHarmonicScoreChain c := by
    intro c hzd ⟨η, hη, hpos⟩
    have h6 : Tendsto (fun r : ℝ => 2304 * (volume.real (attracting ∩ ball c (6 * r)) /
        (π * (6 * r) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
      have hmul6 : Tendsto (fun r : ℝ => (6 : ℝ) * r) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun r : ℝ => (6 : ℝ) * r) (𝓝[>] 0) (𝓝 ((6 : ℝ) * 0)) :=
            tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
          rwa [mul_zero] at h0
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact mul_pos (by norm_num) hr
      simpa using (hzd.comp hmul6).const_mul 2304
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        2304 * (volume.real (attracting ∩ ball c (6 * r)) / (π * (6 * r) ^ 2)) < η :=
      h6.eventually (gt_mem_nhds hη)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_lt⟩ := hev
    obtain ⟨r, m, V, hr, hrδ, _hm1, hann, hper, hsep, hharm_lo⟩ := hpos δ hδ
    have hr_dist : dist r (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      exact hrδ
    have hlt := hδ_lt hr_dist hr
    have hbd := (vanishingL2_dyadic_score_harmonic_and_annulus_packing hr V hann hper hsep).1
    linarith
  have hnull : volume {c : ℂ | Renorm.InfiniteReturns c ∧ PositiveHarmonicScoreChain c} = 0 := by
    refine measure_mono_null (fun c hc => ?_) ae_zero_attracting_density_of_exceptional.2
    exact ⟨hc.1, fun hzd => hneg hzd hc.2⟩
  refine ⟨hneg, hnull, ?_⟩
  rw [volume_infiniteReturns_eq_zero_iff_fourfold_vanishingL2_cells]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h3, h4⟩
    refine measure_mono_null (fun c hc => ?_) h2
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h3, h4⟩
    refine measure_mono_null (fun c hc => ?_) h2
    have hms := (vanishingL2_dyadic_multiscale_disjoint_shells hc.2.2.2.2).1
    have hnh := hneg hc.2.2.2.2.2.1
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hms, hnh⟩

end

end MandelbrotArea.QuadTransferKoebeMultiScalePerturbBridge
