module

public import MandelbrotArea.QuadTransferKoebeCauchyHarnackPeerBridge
public import MandelbrotArea.SurgeryMarginFloor
public import MandelbrotArea.LocalCubicRateParameter
public import MandelbrotArea.QuadTransferLowGainClashBridge
public import MandelbrotArea.QuadTransferAdaptiveBandClockClusterBridge
public import MandelbrotArea.ShapeExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 135: Macroscopic-Window Proximity/Gain & Surgery Margin Lock, Strict-Interior Low-Clash & Clock Exclusion, and Baby-Mandelbrot Shape-Excess/Deficit Convergence

Building directly on Pass 134 (QuadTransferKoebeCauchyHarnackPeerBridge.lean):

1. **Original Theorem 1 (macroscopicWindowPeer_proximity_gain_and_gap_lock):**
   At every c ∉ attracting with MacroscopicWindowPeer c (no ThickAt required), witnessing
   (U, r) satisfy infinitely often (with n := period (U k) - 1):
   - 4 * r k ≤ Contacts.proximity c (n - 1),
   - Contacts.proximity c n ≤ dist c (central (U k)).val < 4 * r k,
   - 0 < Contacts.gain c n and 4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c n,
   - period (Contacts.closest c n) = period (U k) and
     Contacts.Gap c (Contacts.closest c n) (Contacts.gain c n).

2. **Original Theorem 2 (macroscopicWindowPeer_margin_barrier_floor_and_multiplier_rate):**
   At every c ∉ attracting with MacroscopicWindowPeer c, infinitely many shrinking disks
   ball c (2 * r k) (with r k → 0 and period (U k) → ∞) carry the simultaneous unconditional
   surgery margin controls (Margin.barrier, Margin.lower, LocalCubic.Rate.chart).

3. **Original Theorem 3 (macroscopicWindowPeer_strict_interior_low_clash & macroscopicWindowPeer_super_clock_gain_null):**
   - Pointwise on c ∈ exceptional ∧ ¬Ample c: strict interior margin
     dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k excludes Low c C (period (U k)) ∧ ‖dyn c (period (U k))‖ ≤ δ
     (and excludes Low c C (period (U k)) unconditionally when inf_m ‖dyn c m‖ = 0).
   - Planar measure-zero elimination: MacroscopicWindowPeer with super-clock gain has measure 0.

4. **Original Theorem 4 (hasFixedScalePeer_shape_excess_deficit_and_layer_convergence):**
   On every HasFixedScalePeer c (Cells 1, 2, and 4), witnessing (U, D, r) satisfy Shape.excess,
   Shape.deficit, Shape.layer_limit, and full attracting-mass recovery
   volume.real (attracting ∩ Shape.attractors (U k)) → volume.real attracting.

5. **Original Theorem 5 (volume_infiniteReturns_eq_zero_iff_fivefold_gain_margin_cells):**
   Upgrades Pass 134's exact 5-cell equivalence for volume {c : ℂ | Renorm.InfiniteReturns c} = 0
   by equipping Cell 1 with MacroscopicGainMarginLock c ∧ ¬Ample c and Cell 2 with ¬Ample c.
-/

namespace MandelbrotArea.QuadTransferKoebeGainMarginBridge

noncomputable section

open scoped Topology Real ENNReal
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
open MandelbrotArea.Periods.QuadTransferAdaptiveBandClockClusterBridge

/-- Combined proximity/gain/gap lock and uniform surgery margin barrier, derivative floor, and
multiplier rate on shrinking macroscopic-window disks at parameter c. -/
@[expose] public def MacroscopicGainMarginLock (c : ℂ) : Prop :=
  ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun k => period (U k)) atTop atTop ∧
    ∃ᶠ k in atTop,
      0 < r k ∧
      2 ≤ period (U k) ∧
      4 * r k ≤ Contacts.proximity c (period (U k) - 2) ∧
      Contacts.proximity c (period (U k) - 1) ≤ dist c (central (U k)).val ∧
      dist c (central (U k)).val < 4 * r k ∧
      0 < Contacts.gain c (period (U k) - 1) ∧
      4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c (period (U k) - 1) ∧
      period (Contacts.closest c (period (U k) - 1)) = period (U k) ∧
      Contacts.Gap c (Contacts.closest c (period (U k) - 1)) (Contacts.gain c (period (U k) - 1)) ∧
      (∀ (H : ↑components) (x : ℂ), x ∈ H.val → x ∈ ball c (2 * r k) →
        ((period (U k) - 1 : ℕ) : ℝ) * Surgery.Tangent.depth H x ≤
          2 * 10 ^ 21 * (period H : ℝ)) ∧
      (∀ (x : ℂ), x ∈ ball c (2 * r k) → ∀ i : ℕ, i ≤ period (U k) - 1 →
        1 ≤ Real.exp (2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ)) *
          (((i : ℝ) + 1) ^ 3 * ‖dyn x i‖)) ∧
      (∀ (H : ↑components) (z : ℂ), period H ≤ period (U k) - 1 → ‖z‖ < 1 →
        Dirichlet.g H z ∈ ball c (2 * r k) →
        Real.exp (-(2 * 10 ^ 24 / ((period (U k) - 1 : ℕ) : ℝ))) ^ period H ≤ ‖z‖)

private lemma clear_of_window_and_dist
    {c : ℂ} {H : ↑components} {R : ℝ}
    (hwin : Punctures.Shape.Window H R)
    (hdist : dist c (central H).val < 4 * R) :
    Schottky.clear c (4 * R) (period H - 1) := by
  intro t ht i hi
  have ht_in : t ∈ ball (central H).val (8 * R) := by
    rw [Metric.mem_ball] at ht ⊢
    have htri := dist_triangle t c (central H).val
    linarith
  exact hwin.free t ht_in i hi

private lemma proximity_prev_ge_of_clear
    {c : ℂ} {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hcl : Schottky.clear c R n) :
    R ≤ Contacts.proximity c (n - 1) := by
  by_contra hlt
  push Not at hlt
  have hspec := (Contacts.closest_spec c (n - 1)).1
  have hG_per : period (Contacts.closest c (n - 1)) ≤ n := by omega
  have hG_in : (central (Contacts.closest c (n - 1))).val ∈ ball c R := by
    rw [Metric.mem_ball, dist_comm]
    exact hlt
  have hG_pos : 0 < period (Contacts.closest c (n - 1)) := period_pos _
  exact hcl (central (Contacts.closest c (n - 1))).val hG_in
    (period (Contacts.closest c (n - 1)) - 1) (by omega) (central_hit _).hit

/-- Original Theorem 1 (Cell 1 — Exact Contacts.proximity, Contacts.gain, and Contacts.Gap Lock on
MacroscopicWindowPeer). -/
public theorem macroscopicWindowPeer_proximity_gain_and_gap_lock
    {c : ℂ} (hna : c ∉ attracting) (hmac : MacroscopicWindowPeer c) :
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      ∃ᶠ k in atTop,
        0 < r k ∧
        2 ≤ period (U k) ∧
        4 * r k ≤ Contacts.proximity c (period (U k) - 2) ∧
        Contacts.proximity c (period (U k) - 1) ≤ dist c (central (U k)).val ∧
        dist c (central (U k)).val < 4 * r k ∧
        0 < Contacts.gain c (period (U k) - 1) ∧
        4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c (period (U k) - 1) ∧
        period (Contacts.closest c (period (U k) - 1)) = period (U k) ∧
        Contacts.Gap c (Contacts.closest c (period (U k) - 1)) (Contacts.gain c (period (U k) - 1)) := by
  obtain ⟨U, r, hwin, hr0, hper, hfreq⟩ := hmac
  have hper2 : ∀ᶠ k in atTop, 2 ≤ period (U k) := hper.eventually (eventually_ge_atTop 2)
  refine ⟨U, r, hr0, hper, ?_⟩
  refine ((hfreq.and_eventually hwin).and_eventually hper2).mono ?_
  rintro k ⟨⟨⟨hrpos, hdist⟩, hwk⟩, hp2⟩
  have hcl : Schottky.clear c (4 * r k) (period (U k) - 1) :=
    clear_of_window_and_dist hwk hdist
  set n : ℕ := period (U k) - 1
  have hn1 : 1 ≤ n := by omega
  have hn_sub : n - 1 = period (U k) - 2 := by omega
  have hn_succ : n + 1 = period (U k) := by omega
  have hprox_prev : 4 * r k ≤ Contacts.proximity c (n - 1) := proximity_prev_ge_of_clear hn1 hcl
  have hprox_cur : Contacts.proximity c n ≤ dist c (central (U k)).val :=
    (Contacts.closest_spec c n).2 (U k) (by omega)
  have hprox_pos : 0 < Contacts.proximity c n := Contacts.proximity_pos hna n
  have hdist_pos : 0 < dist c (central (U k)).val := center_dist_pos hna (U k)
  have hgain_lb : 4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c n := by
    rw [Contacts.gain]
    have hdiv1 : 4 * r k / dist c (central (U k)).val ≤ 4 * r k / Contacts.proximity c n :=
      div_le_div_of_nonneg_left (by positivity) hprox_pos hprox_cur
    have hdiv2 : 4 * r k / Contacts.proximity c n ≤ Contacts.proximity c (n - 1) / Contacts.proximity c n :=
      div_le_div_of_nonneg_right hprox_prev hprox_pos.le
    linarith
  have hgain_pos : 0 < Contacts.gain c n := by
    have h1 : 1 < 4 * r k / dist c (central (U k)).val := (one_lt_div hdist_pos).mpr hdist
    linarith
  have hgap := Contacts.gap_at_gain hna hgain_pos
  rw [hn_succ] at hgap
  rw [hn_sub] at hprox_prev
  exact ⟨hrpos, hp2, hprox_prev, hprox_cur, hdist, hgain_pos, hgain_lb, hgap.1, hgap.2⟩

/-- Original Theorem 2 (Cell 1 — Uniform Surgery Margin Barrier, Derivative Floor, and Multiplier
Rate on Shrinking MacroscopicWindowPeer Disks). -/
public theorem macroscopicWindowPeer_margin_barrier_floor_and_multiplier_rate
    {c : ℂ} (hna : c ∉ attracting) (hmac : MacroscopicWindowPeer c) :
    MacroscopicGainMarginLock c := by
  obtain ⟨U, r, hwin, hr0, hper, hfreq⟩ := hmac
  have hper2 : ∀ᶠ k in atTop, 2 ≤ period (U k) := hper.eventually (eventually_ge_atTop 2)
  refine ⟨U, r, hr0, hper, ?_⟩
  refine ((hfreq.and_eventually hwin).and_eventually hper2).mono ?_
  rintro k ⟨⟨⟨hrpos, hdist⟩, hwk⟩, hp2⟩
  have hcl : Schottky.clear c (4 * r k) (period (U k) - 1) :=
    clear_of_window_and_dist hwk hdist
  set n : ℕ := period (U k) - 1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_sub : n - 1 = period (U k) - 2 := by omega
  have hn_succ : n + 1 = period (U k) := by omega
  have hprox_prev : 4 * r k ≤ Contacts.proximity c (n - 1) := proximity_prev_ge_of_clear hn1 hcl
  have hprox_cur : Contacts.proximity c n ≤ dist c (central (U k)).val :=
    (Contacts.closest_spec c n).2 (U k) (by omega)
  have hprox_pos : 0 < Contacts.proximity c n := Contacts.proximity_pos hna n
  have hdist_pos : 0 < dist c (central (U k)).val := center_dist_pos hna (U k)
  have hgain_lb : 4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c n := by
    rw [Contacts.gain]
    have hdiv1 : 4 * r k / dist c (central (U k)).val ≤ 4 * r k / Contacts.proximity c n :=
      div_le_div_of_nonneg_left (by positivity) hprox_pos hprox_cur
    have hdiv2 : 4 * r k / Contacts.proximity c n ≤ Contacts.proximity c (n - 1) / Contacts.proximity c n :=
      div_le_div_of_nonneg_right hprox_prev hprox_pos.le
    linarith
  have hgain_pos : 0 < Contacts.gain c n := by
    have h1 : 1 < 4 * r k / dist c (central (U k)).val := (one_lt_div hdist_pos).mpr hdist
    linarith
  have hgap := Contacts.gap_at_gain hna hgain_pos
  rw [hn_succ] at hgap
  rw [hn_sub] at hprox_prev
  have hbar : ∀ (H : ↑components) (x : ℂ), x ∈ H.val → x ∈ ball c (2 * r k) →
      (n : ℝ) * Surgery.Tangent.depth H x ≤ 2 * 10 ^ 21 * (period H : ℝ) := by
    intro H x hxH hxb
    have hdx : dist c x < 2 * r k := by rw [Metric.mem_ball, dist_comm] at hxb; exact hxb
    have hdx4 : dist c x < 4 * r k := by linarith
    have hsub : 2 * r k ≤ 4 * r k - dist c x := by linarith
    have hb := Surgery.Margin.barrier hna hcl hdx4 hxH
    have hdepth_nn : 0 ≤ Surgery.Tangent.depth H x := (Surgery.Tangent.depth_pos hxH).le
    have h1 : (n : ℝ) * (2 * r k) * Surgery.Tangent.depth H x ≤
        (n : ℝ) * (4 * r k - dist c x) * Surgery.Tangent.depth H x := by
      nlinarith [mul_nonneg hn_pos.le hdepth_nn]
    have h2 : (n : ℝ) * (2 * r k) * Surgery.Tangent.depth H x ≤
        10 ^ 21 * (4 * r k) * (period H : ℝ) := h1.trans hb
    nlinarith
  have hfloor : ∀ (x : ℂ), x ∈ ball c (2 * r k) → ∀ i : ℕ, i ≤ n →
      1 ≤ Real.exp (2 * 10 ^ 24 * (i : ℝ) / (n : ℝ)) * (((i : ℝ) + 1) ^ 3 * ‖dyn x i‖) := by
    intro x hxb i hi
    have hdx : dist c x < 2 * r k := by rw [Metric.mem_ball, dist_comm] at hxb; exact hxb
    have hdx4 : dist c x < 4 * r k := by linarith
    have hsub : 2 * r k ≤ 4 * r k - dist c x := by linarith
    refine Surgery.Margin.lower hna hcl hdx4 hi (by positivity) ?_
    have hcancel : (2 * 10 ^ 24 * (i : ℝ) / (n : ℝ)) * (n : ℝ) = 2 * 10 ^ 24 * (i : ℝ) :=
      div_mul_cancel₀ _ hn_pos.ne'
    rw [hcancel]
    nlinarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i]
  have hrate : ∀ (H : ↑components) (z : ℂ), period H ≤ n → ‖z‖ < 1 →
      Dirichlet.g H z ∈ ball c (2 * r k) →
      Real.exp (-(2 * 10 ^ 24 / (n : ℝ))) ^ period H ≤ ‖z‖ := by
    intro H z hH hz hzb
    have hdz : dist c (Dirichlet.g H z) < 2 * r k := by
      rw [Metric.mem_ball, dist_comm] at hzb; exact hzb
    have hdz4 : dist c (Dirichlet.g H z) < 4 * r k := by linarith
    have hsub : 2 * r k ≤ 4 * r k - dist c (Dirichlet.g H z) := by linarith
    refine Visits.LocalCubic.Rate.chart hna hcl hdz4 hz hH ?_
    have hcancel : (2 * 10 ^ 24 / (n : ℝ)) * (n : ℝ) = 2 * 10 ^ 24 :=
      div_mul_cancel₀ _ hn_pos.ne'
    have hmul : (2 * 10 ^ 24 / (n : ℝ)) * ((n : ℝ) * (4 * r k - dist c (Dirichlet.g H z))) =
        2 * 10 ^ 24 * (4 * r k - dist c (Dirichlet.g H z)) := by
      rw [← mul_assoc, hcancel]
    rw [hmul]
    nlinarith
  exact ⟨hrpos, hp2, hprox_prev, hprox_cur, hdist, hgain_pos, hgain_lb, hgap.1, hgap.2,
    hbar, hfloor, hrate⟩

/-- Original Theorem 3A (Cell 1 — Strict-Interior Macroscopic-Window Low-Clash). -/
public theorem macroscopicWindowPeer_strict_interior_low_clash
    {c : ℂ} {U : ℕ → ↑components} {r : ℕ → ℝ} {C ε : ℝ}
    (hexc : c ∈ exceptional) (hnotA : ¬Ample c) (hC : 1 ≤ C) (hε : 0 < ε)
    (hwin : ∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k))
    (hper : Tendsto (fun k => period (U k)) atTop atTop) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
      ¬(Visits.Low c C (period (U k)) ∧ ‖dyn c (period (U k))‖ ≤ δ)) ∧
    ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
      ∀ᶠ k in atTop,
        0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
        ¬Visits.Low c C (period (U k))) := by
  have hna : c ∉ attracting := hexc.2
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop :=
    (tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hper (b + 1)
      exact ⟨N, fun k hk => by have := hN k hk; omega⟩)
  have hgain_of_margin : ∀ᶠ k in atTop,
      0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
      ε ≤ Contacts.gain c (period (U k) - 1) := by
    filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2)] with k hwk hp2 hrpos hmarg
    have h1ε : 0 < 1 + ε := by linarith
    have hdist : dist c (central (U k)).val < 4 * r k := by
      have hlt : 4 / (1 + ε) < 4 := by
        rw [div_lt_iff₀ h1ε]
        linarith
      nlinarith
    have hcl : Schottky.clear c (4 * r k) (period (U k) - 1) :=
      clear_of_window_and_dist hwk hdist
    set n : ℕ := period (U k) - 1
    have hn1 : 1 ≤ n := by omega
    have hprox_prev : 4 * r k ≤ Contacts.proximity c (n - 1) := proximity_prev_ge_of_clear hn1 hcl
    have hprox_cur : Contacts.proximity c n ≤ dist c (central (U k)).val :=
      (Contacts.closest_spec c n).2 (U k) (by omega)
    have hprox_pos : 0 < Contacts.proximity c n := Contacts.proximity_pos hna n
    have hdist_pos : 0 < dist c (central (U k)).val := center_dist_pos hna (U k)
    have hgain_lb : 4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c n := by
      rw [Contacts.gain]
      have hdiv1 : 4 * r k / dist c (central (U k)).val ≤ 4 * r k / Contacts.proximity c n :=
        div_le_div_of_nonneg_left (by positivity) hprox_pos hprox_cur
      have hdiv2 : 4 * r k / Contacts.proximity c n ≤ Contacts.proximity c (n - 1) / Contacts.proximity c n :=
        div_le_div_of_nonneg_right hprox_prev hprox_pos.le
      linarith
    have hratio : 1 + ε ≤ 4 * r k / dist c (central (U k)).val := by
      rw [le_div_iff₀ hdist_pos]
      have hmul := mul_le_mul_of_nonneg_left hmarg h1ε.le
      have hrew : (1 + ε) * (4 / (1 + ε) * r k) = 4 * r k := by field_simp [h1ε.ne']
      linarith
    linarith
  constructor
  · obtain ⟨δ, hδ, hEv⟩ := low_small_dyn_forces_gain_small_of_not_ample hexc hnotA hC hε
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hgain_of_margin, hper_sub.eventually hEv,
      hper.eventually (eventually_ge_atTop 2)] with k hgk hEk hp2 hrpos hmarg ⟨hlow, hdyn⟩
    have hsucc : period (U k) - 1 + 1 = period (U k) := by omega
    rw [hsucc] at hEk
    exact (hgk hrpos hmarg).not_gt (hEk hlow hdyn)
  · intro hinf0
    have hEv := low_implies_gain_small_of_inf_dyn_zero_of_not_ample hexc hnotA hC hε hinf0
    filter_upwards [hgain_of_margin, hper_sub.eventually hEv,
      hper.eventually (eventually_ge_atTop 2)] with k hgk hEk hp2 hrpos hmarg hlow
    have hsucc : period (U k) - 1 + 1 = period (U k) := by omega
    rw [hsucc] at hEk
    exact (hgk hrpos hmarg).not_gt (hEk hlow)

/-- Original Theorem 3B (Cell 1 — Unconditional Planar Measure-Zero Elimination of Super-Clock
Macroscopic-Window Gain). -/
public theorem macroscopicWindowPeer_super_clock_gain_null :
    volume {c : ℂ | c ∉ attracting ∧
      ∃ (U : ℕ → ↑components) (r : ℕ → ℝ) (K A : ℝ),
        0 < K ∧ 0 < A ∧
        (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
        Tendsto (fun k => period (U k)) atTop atTop ∧
        ∃ᶠ k in atTop,
          0 < r k ∧ dist c (central (U k)).val < 4 * r k ∧
          ‖dyn c (period (U k))‖ ≤ A ∧
          K * (period (U k) : ℝ) ≤
            (4 * r k / dist c (central (U k)).val - 1) * Real.log ((period (U k) : ℝ) + 1)} = 0 := by
  refine measure_mono_null (fun c hc => ?_) clock_cluster_coverage_null
  rcases hc with ⟨hna, U, r, K, A, hK, hA, hwin, hper, hfreq⟩
  refine ⟨hna, Or.inl ⟨K, A, hK, hA, ?_⟩⟩
  rw [frequently_atTop]
  intro N
  have hper_ge : ∀ᶠ k in atTop, max 2 (N + 1) ≤ period (U k) :=
    hper.eventually (eventually_ge_atTop (max 2 (N + 1)))
  obtain ⟨k, ⟨⟨hrpos, hdist, hdyn, hclk⟩, hwk⟩, hpk⟩ :=
    ((hfreq.and_eventually hwin).and_eventually hper_ge).exists
  have hp2 : 2 ≤ period (U k) := (le_max_left _ _).trans hpk
  have hpN : N ≤ period (U k) - 1 := by
    have : N + 1 ≤ period (U k) := (le_max_right _ _).trans hpk
    omega
  set n : ℕ := period (U k) - 1
  have hn1 : 1 ≤ n := by omega
  have hn_succ : n + 1 = period (U k) := by omega
  have hcl : Schottky.clear c (4 * r k) n := clear_of_window_and_dist hwk hdist
  have hprox_prev : 4 * r k ≤ Contacts.proximity c (n - 1) := proximity_prev_ge_of_clear hn1 hcl
  have hprox_cur : Contacts.proximity c n ≤ dist c (central (U k)).val :=
    (Contacts.closest_spec c n).2 (U k) (by omega)
  have hprox_pos : 0 < Contacts.proximity c n := Contacts.proximity_pos hna n
  have hgain_lb : 4 * r k / dist c (central (U k)).val - 1 ≤ Contacts.gain c n := by
    rw [Contacts.gain]
    have hdiv1 : 4 * r k / dist c (central (U k)).val ≤ 4 * r k / Contacts.proximity c n :=
      div_le_div_of_nonneg_left (by positivity) hprox_pos hprox_cur
    have hdiv2 : 4 * r k / Contacts.proximity c n ≤ Contacts.proximity c (n - 1) / Contacts.proximity c n :=
      div_le_div_of_nonneg_right hprox_prev hprox_pos.le
    linarith
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)
  have hcast1 : ((n : ℝ) + 1) = (period (U k) : ℝ) := by exact_mod_cast hn_succ
  have hcast2 : ((n : ℝ) + 2) = (period (U k) : ℝ) + 1 := by linarith
  refine ⟨n, hpN, ?_, ?_⟩
  · rwa [hn_succ]
  · rw [hcast1, hcast2]
    exact hclk.trans (mul_le_mul_of_nonneg_right hgain_lb (by rwa [← hcast2]))

/-- Original Theorem 4 (Cells 1, 2 & 4 — Baby-Mandelbrot Shape.excess, Shape.deficit,
Shape.layer_limit, and Full Attracting-Mass Recovery on HasFixedScalePeer). -/
public theorem hasFixedScalePeer_shape_excess_deficit_and_layer_convergence
    {c : ℂ} (hpeer : HasFixedScalePeer c) :
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => Perturbation.localTotal (U k)) atTop
        (𝓝 (-2 * (volume.real attracting : ℂ))) ∧
      Tendsto (fun k => volume.real (Punctures.Shape.domain (U k) \ M)) atTop (𝓝 0) ∧
      Tendsto (fun k => volume.real (attracting \ Punctures.Shape.attractors (U k))) atTop (𝓝 0) ∧
      (∀ m : ℕ, Tendsto (fun k => volume.real (Punctures.Shape.slice (U k) m)) atTop
        (𝓝 (Periods.area m))) ∧
      Tendsto (fun k => volume.real (attracting ∩ Punctures.Shape.attractors (U k))) atTop
        (𝓝 (volume.real attracting)) := by
  obtain ⟨U, _D, r, hwin, hrjac, _hjac, hper, hr0, _htot, _hatom, hloc, _hD⟩ :=
    hasFixedScalePeer_perturb_limit_and_period_atTop hpeer
  have hexcess : Tendsto (fun k => volume.real (Punctures.Shape.domain (U k) \ M)) atTop (𝓝 0) :=
    Punctures.Shape.excess hwin hrjac
  have hdeficit :
      Tendsto (fun k => volume.real (attracting \ Punctures.Shape.attractors (U k))) atTop (𝓝 0) :=
    Punctures.Shape.deficit hwin hrjac
  have hlayer : ∀ m : ℕ,
      Tendsto (fun k => volume.real (Punctures.Shape.slice (U k) m)) atTop (𝓝 (Periods.area m)) :=
    fun m => Punctures.Shape.layer_limit hwin hrjac m
  have hattr_fin : volume attracting ≠ ⊤ :=
    measure_ne_top_of_subset all_subset Interior.finite_M
  have hinter_eq : ∀ k : ℕ,
      volume.real (attracting ∩ Punctures.Shape.attractors (U k)) =
        volume.real attracting - volume.real (attracting \ Punctures.Shape.attractors (U k)) := by
    intro k
    have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := attracting)
      (Punctures.Shape.attractors_measurable (U k)) hattr_fin
    linarith
  have hinter_lim :
      Tendsto (fun k => volume.real (attracting ∩ Punctures.Shape.attractors (U k))) atTop
        (𝓝 (volume.real attracting)) := by
    have hsub : Tendsto
        (fun k => volume.real attracting - volume.real (attracting \ Punctures.Shape.attractors (U k)))
        atTop (𝓝 (volume.real attracting - 0)) :=
      tendsto_const_nhds.sub hdeficit
    rw [sub_zero] at hsub
    exact hsub.congr fun k => (hinter_eq k).symm
  exact ⟨U, r, hwin, hrjac, hper, hr0, hloc, hexcess, hdeficit, hlayer, hinter_lim⟩

/-- Original Theorem 5 (Upgraded 5-Cell Equivalence for volume {c | InfiniteReturns c} = 0):
Equips Cell 1 with MacroscopicGainMarginLock c ∧ ¬Ample c and Cell 2 with ¬Ample c. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_gain_margin_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_cauchy_perturb_cells]
  have hcell1_iff :
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c ∧
        ZeroFreeCauchyMacroWindow c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c} = 0 := by
    constructor
    · intro h0
      refine measure_mono_null (fun c hc => ?_) h0
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
    · intro h0
      have hsub :
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
            HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c ∧
            ZeroFreeCauchyMacroWindow c} ⊆
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
            HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧ ThickAt exceptional c ∧
            ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c} ∪
          {c : ℂ | c ∈ M ∧ Ample c} := by
        rintro c ⟨hinf, hrb, hpeer, hmac, hth, hzf⟩
        by_cases hamp : Ample c
        · right; exact ⟨hinf.exceptional_mem.1, hamp⟩
        · left
          exact ⟨hinf, hrb, hpeer, hmac, hth, hzf,
            macroscopicWindowPeer_margin_barrier_floor_and_multiplier_rate
              hinf.exceptional_mem.2 hmac, hamp⟩
      exact measure_mono_null hsub (measure_union_null h0 ample_null)
  have hcell2_iff :
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} = 0 := by
    constructor
    · intro h0
      refine measure_mono_null (fun c hc => ?_) h0
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    · intro h0
      have hsub :
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
            HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c} ⊆
          {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
            HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} ∪
          {c : ℂ | c ∈ M ∧ Ample c} := by
        rintro c ⟨hinf, hrb, hpeer, hmic, hzd⟩
        by_cases hamp : Ample c
        · right; exact ⟨hinf.exceptional_mem.1, hamp⟩
        · left; exact ⟨hinf, hrb, hpeer, hmic, hzd, hamp⟩
      exact measure_mono_null hsub (measure_union_null h0 ample_null)
  rw [hcell1_iff, hcell2_iff]

end

end MandelbrotArea.QuadTransferKoebeGainMarginBridge
