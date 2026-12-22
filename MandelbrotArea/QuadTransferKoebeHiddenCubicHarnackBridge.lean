module

public import MandelbrotArea.QuadTransferKoebeHiddenMarginBarrierBridge
public import MandelbrotArea.CubicHarnack
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 139: Two-Sided Cubic Harnack & Sublevel Inradius / Sphere-Crossing Lock on `Periods.hidden` and Macroscopic-Window Cubic Harnack Core on Cell 1

Building directly on Pass 138 (`QuadTransferKoebeHiddenMarginBarrierBridge.lean`):

1. **Original Theorem 1 (`hidden_two_sided_cubic_harnack_and_sublevel_inradius_lock`):**
   Pointwise on EVERY `c ∈ Periods.hidden` (Cells 4 & 5, `R₀ := Metric.infDist c Mᶜ > 0`, no `ThickAt`):
   For every `n : ℕ` and every `A > 1` with `((n : ℝ) + 1) ^ 3 * ‖dyn c n‖ ≤ A`:
   - **Global multiplicative Harnack on `ball c R₀`:** for EVERY `z ∈ ball c R₀`,
     `A ^ (-(2 * dist c z / (R₀ - dist c z))) * ‖dyn c n‖ ≤ ‖dyn z n‖` and
     `‖dyn z n‖ ≤ A ^ (2 * dist c z / (R₀ - dist c z)) * ‖dyn c n‖`.
   - **Two-sided constant-`e` Harnack on the logarithmic core:** for EVERY
     `z ∈ ball c (R₀ / (1 + 2 * Real.log A))`,
     `Real.exp (-1) * ‖dyn c n‖ ≤ ‖dyn z n‖ ≤ Real.exp 1 * ‖dyn c n‖`.
   - **Sublevel inradius & 2-D area floor:** whenever `Real.exp 1 * ‖dyn c n‖ < B`,
     `ball c (R₀ / (1 + 2 * Real.log A)) ⊆ Sublevel.piece c n B`, and whenever `0 < n`,
     `π * (R₀ / (1 + 2 * Real.log A)) ^ 2 ≤ volume.real (Sublevel.piece c n B)`.

2. **Original Theorem 2 (`hidden_sublevel_piece_sphere_crossing_and_halfB_logarithmic_core`):**
   - **Sphere-Crossing Theorem (pointwise on EVERY `c ∈ Periods.hidden`):** whenever `0 < n`
     and `‖dyn c n‖ < B`, for EVERY `r ∈ Ioo 0 R₀` there exists `w ∈ sphere c r` with
     `w ∈ Sublevel.piece c n B` and `‖dyn w n‖ < B`.
   - **Half B Logarithmic-Core + Sphere-Crossing + Barrier-Blowup Lock:** on every
     `c ∈ Periods.hidden` with `Renorm.InfiniteReturns c` and `inf_m ‖dyn c m‖ = 0`, for every
     `C ≥ 1`, `B > 0`, `K : ℝ`, eventually along `Visits.Low c C (n + 1)`,
     `ball c (R₀ / (1 + 2 * Real.log (2 * C * ((n + 1 : ℝ) + 1) ^ 3))) ⊆ Sublevel.piece c (n + 1) B`,
     `Sublevel.piece c (n + 1) B` crosses every `sphere c r` (`0 < r < R₀`), and
     `K < Surgery.Barrier.total c (n + 1) B` with nonempty `roots c (n + 1) B` outside `ball c R₀`.

3. **Original Theorem 3 (`macroscopicWindowPeer_cubic_harnack_and_sublevel_core`):**
   Pointwise on EVERY `c ∉ attracting` with `MacroscopicWindowPeer c` (all of Cell 1 — both
   `StrictInterior` and `BoundaryHugging`, without `ThickAt`):
   On infinitely many shrinking macroscopic-window disks `ball c (2 * r k)` (`r k → 0`,
   `period (U k) → ∞`), for every `i : ℕ` with `2 * 10 ^ 24 * i ≤ period (U k) - 1` and every
   `A > 1` with `Real.exp 1 * ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ≤ A`:
   - `‖dyn z i‖ ≤ Real.exp 1 * ‖dyn c i‖` on `ball c (2 * r k / (1 + 2 * Real.log A))`, and
   - `ball c (2 * r k / (1 + 2 * Real.log A)) ⊆ Sublevel.piece c i B` whenever
     `Real.exp 1 * ‖dyn c i‖ < B`.

4. **Original Theorem 4 (`volume_infiniteReturns_eq_zero_iff_fivefold_cubic_harnack_cells`):**
   Upgrades Pass 138's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   by equipping Cells 4 & 5 on `Periods.hidden` pointwise with the logarithmic-core
   `Sublevel.piece` containment and sphere-crossing property.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenCubicHarnackBridge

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
open MandelbrotArea.QuadTransferKoebeGainMarginBridge
open MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge
open MandelbrotArea.QuadTransferKoebeHiddenShellPrefixBridge
open MandelbrotArea.QuadTransferKoebeHiddenMarginBarrierBridge

/-- Helper: two-sided multiplicative Harnack bound from Borel–Carathéodory on a disk where
an analytic function satisfies a uniform lower bound `1 ≤ B * ‖f x‖`. -/
private lemma two_sided_multiplicative_harnack_of_lower
    {f : ℂ → ℂ} {c z : ℂ} {R B A : ℝ}
    (hR : 0 < R) (hB : 0 < B) (hA : 1 < A)
    (hf : AnalyticOnNhd ℂ f (ball c R))
    (hlow : ∀ x ∈ ball c R, 1 ≤ B * ‖f x‖)
    (hfc : B * ‖f c‖ ≤ A)
    (hz : z ∈ ball c R) :
    A ^ (-(2 * dist c z / (R - dist c z))) * ‖f c‖ ≤ ‖f z‖ ∧
    ‖f z‖ ≤ A ^ (2 * dist c z / (R - dist c z)) * ‖f c‖ := by
  have hpos : ∀ x ∈ ball c R, 0 < ‖f x‖ := fun x hx =>
    pos_of_mul_pos_right (one_pos.trans_le (hlow x hx)) hB.le
  obtain ⟨g, hg, _, hexp⟩ := hf.exists_log fun x hx => norm_pos_iff.mp (hpos x hx)
  have hc_mem : c ∈ ball c R := mem_ball_self hR
  have hlog_eq : ∀ x ∈ ball c R, Real.log ‖f x‖ = (g x).re := fun x hx => by
    rw [hexp x hx, Complex.norm_exp, Real.log_exp]
  have hr : AnalyticOnNhd ℂ (fun x => g c - g x) (ball c R) :=
    fun x hx => analyticAt_const.sub (hg x hx)
  have hre_le : ∀ x ∈ ball c R, (g c - g x).re ≤ Real.log A := by
    intro x hx
    have h0 := Real.log_nonneg (hlow x hx)
    have h1 := Real.log_le_log (mul_pos hB (hpos c hc_mem)) hfc
    rw [Real.log_mul hB.ne' (hpos x hx).ne', hlog_eq x hx] at h0
    rw [Real.log_mul hB.ne' (hpos c hc_mem).ne', hlog_eq c hc_mem] at h1
    rw [Complex.sub_re]
    linarith
  have hbc := Visits.from_real hR (Real.log_pos hA) hr (sub_self _) hre_le hz
  have habs := (Complex.abs_re_le_norm (g c - g z)).trans hbc
  rw [Complex.sub_re, abs_le] at habs
  have hApos : 0 < A := zero_lt_one.trans hA
  set α : ℝ := 2 * dist c z / (R - dist c z)
  have hα_mul : 2 * Real.log A * dist c z / (R - dist c z) = Real.log A * α := by
    dsimp only [α]
    ring
  rw [hα_mul] at habs
  have hpow_pos : A ^ α = Real.exp (Real.log A * α) := Real.rpow_def_of_pos hApos α
  have hpow_neg : A ^ (-α) = Real.exp (Real.log A * (-α)) := Real.rpow_def_of_pos hApos (-α)
  constructor
  · rw [hexp c hc_mem, hexp z hz, Complex.norm_exp, Complex.norm_exp, hpow_neg,
      ← Real.exp_add, Real.exp_le_exp]
    linarith [habs.2]
  · rw [hexp c hc_mem, hexp z hz, Complex.norm_exp, Complex.norm_exp, hpow_pos,
      ← Real.exp_add, Real.exp_le_exp]
    linarith [habs.1]

/-- Original Theorem 1 (Cells 4 & 5 — Global Multiplicative Harnack, Two-Sided Constant-`e`
Cubic Harnack on the Logarithmic Core, and `Sublevel.piece` Inradius & Area Floor on
`Periods.hidden`). -/
public theorem hidden_two_sided_cubic_harnack_and_sublevel_inradius_lock
    {c : ℂ} (hh : c ∈ Periods.hidden) (n : ℕ) {A : ℝ}
    (hA : 1 < A) (hfc : ((n : ℝ) + 1) ^ 3 * ‖dyn c n‖ ≤ A) :
    let R₀ := Metric.infDist c Mᶜ
    let r := R₀ / (1 + 2 * Real.log A)
    0 < r ∧ r < R₀ ∧
    (∀ z ∈ ball c R₀,
      A ^ (-(2 * dist c z / (R₀ - dist c z))) * ‖dyn c n‖ ≤ ‖dyn z n‖ ∧
      ‖dyn z n‖ ≤ A ^ (2 * dist c z / (R₀ - dist c z)) * ‖dyn c n‖) ∧
    (∀ z ∈ ball c r,
      Real.exp (-1) * ‖dyn c n‖ ≤ ‖dyn z n‖ ∧
      ‖dyn z n‖ ≤ Real.exp 1 * ‖dyn c n‖) ∧
    (∀ B : ℝ, Real.exp 1 * ‖dyn c n‖ < B →
      ball c r ⊆ Sublevel.piece c n B ∧
      (0 < n → π * r ^ 2 ≤ volume.real (Sublevel.piece c n B))) := by
  dsimp only
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hlock1 := hidden_unconditional_schottky_margin_and_no_deepPoint_lock hh
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hden_gt : 1 < 1 + 2 * Real.log A := by linarith
  have hden_pos : 0 < 1 + 2 * Real.log A := by linarith
  set R₀ := Metric.infDist c Mᶜ
  set r := R₀ / (1 + 2 * Real.log A)
  have hr_pos : 0 < r := div_pos hR₀ hden_pos
  have hr_lt : r < R₀ := div_lt_self hR₀ hden_gt
  have hBpos : 0 < ((n : ℝ) + 1) ^ 3 := by positivity
  have hana : AnalyticOnNhd ℂ (fun z => dyn z n) (ball c R₀) :=
    fun z _ => dyn_analytic z n
  have hlow : ∀ x ∈ ball c R₀, 1 ≤ ((n : ℝ) + 1) ^ 3 * ‖dyn x n‖ :=
    fun x hx => hlock1.2.1 x hx n
  have hglobal : ∀ z ∈ ball c R₀,
      A ^ (-(2 * dist c z / (R₀ - dist c z))) * ‖dyn c n‖ ≤ ‖dyn z n‖ ∧
      ‖dyn z n‖ ≤ A ^ (2 * dist c z / (R₀ - dist c z)) * ‖dyn c n‖ :=
    fun z hz => two_sided_multiplicative_harnack_of_lower hR₀ hBpos hA hana hlow hfc hz
  have htwo : ∀ z ∈ ball c r,
      Real.exp (-1) * ‖dyn c n‖ ≤ ‖dyn z n‖ ∧
      ‖dyn z n‖ ≤ Real.exp 1 * ‖dyn c n‖ := by
    intro z hz
    have hzR₀ : z ∈ ball c R₀ := Metric.ball_subset_ball hr_lt.le hz
    have hdz : dist c z < r := by rwa [Metric.mem_ball, dist_comm] at hz
    have hgap : 0 < R₀ - dist c z := by linarith [hdz, hr_lt]
    have hmul_le : 2 * Real.log A * dist c z ≤ R₀ - dist c z := by
      have h1 : (1 + 2 * Real.log A) * dist c z ≤ R₀ := by
        have h2 := (lt_div_iff₀ hden_pos).mp hdz
        linarith
      linarith
    have hApos : 0 < A := zero_lt_one.trans hA
    set α : ℝ := 2 * dist c z / (R₀ - dist c z)
    have hα_log : Real.log A * α ≤ 1 := by
      dsimp only [α]
      rw [← mul_div_assoc, div_le_one hgap]
      linarith
    have hglob := hglobal z hzR₀
    have hpow_le : A ^ α ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hApos α]
      exact Real.exp_le_exp.mpr hα_log
    have hpow_ge : Real.exp (-1) ≤ A ^ (-α) := by
      rw [Real.rpow_def_of_pos hApos (-α)]
      exact Real.exp_le_exp.mpr (by linarith)
    constructor
    · exact (mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)).trans hglob.1
    · exact hglob.2.trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
  have hsublevel : ∀ B : ℝ, Real.exp 1 * ‖dyn c n‖ < B →
      ball c r ⊆ Sublevel.piece c n B ∧
      (0 < n → π * r ^ 2 ≤ volume.real (Sublevel.piece c n B)) := by
    intro B hB
    have hball_sub : ball c r ⊆ {x : ℂ | ‖dyn x n‖ < B} := fun z hz =>
      (htwo z hz).2.trans_lt hB
    have hpiece_sub : ball c r ⊆ Sublevel.piece c n B :=
      (convex_ball c r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr_pos) hball_sub
    refine ⟨hpiece_sub, fun hn => ?_⟩
    have hvol_ball : volume.real (ball c r) = π * r ^ 2 := by
      simp [Measure.real, Complex.volume_ball, hr_pos.le, mul_comm]
    have hBpos' : 0 < B := lt_of_le_of_lt (by positivity) hB
    have hpiece_fin : volume (Sublevel.piece c n B) ≠ ⊤ :=
      (Sublevel.region c hn hBpos').bounded.measure_lt_top.ne
    rw [← hvol_ball]
    exact measureReal_mono hpiece_sub hpiece_fin
  exact ⟨hr_pos, hr_lt, hglobal, htwo, hsublevel⟩

/-- Original Theorem 2 (Cells 4 & 5 — Sphere-Crossing Theorem on `Periods.hidden` and
Half B Logarithmic-Core + Sphere-Crossing + Barrier-Blowup Lock on
`Periods.hidden ∩ InfiniteReturns`). -/
public theorem hidden_sublevel_piece_sphere_crossing_and_halfB_logarithmic_core
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
      ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
        ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
    (Renorm.InfiniteReturns c →
      (∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
      ∀ C B K : ℝ, 1 ≤ C → 0 < B →
        ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
          ball c (Metric.infDist c Mᶜ /
              (1 + 2 * Real.log (2 * C * (((n + 1 : ℕ) : ℝ) + 1) ^ 3))) ⊆
            Sublevel.piece c (n + 1) B ∧
          (∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c (n + 1) B ∧ ‖dyn w (n + 1)‖ < B) ∧
          K < Surgery.Barrier.total c (n + 1) B ∧
          (Surgery.Barrier.roots c (n + 1) B).Nonempty ∧
          (∀ V ∈ Surgery.Barrier.roots c (n + 1) B,
            Metric.infDist c Mᶜ ≤ dist c (central V).val)) := by
  have hlock2 := hidden_proximity_gain_and_barrier_escape_lock hh
  have hcross : ∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
      ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
        ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B := by
    intro n B hn hltB r ⟨hr0, hrR₀⟩
    have hbar := hlock2.2.2.2 hn hltB
    obtain ⟨V, hV⟩ := hbar.1
    have hVmem : (central V).val ∈ Sublevel.piece c n B :=
      (Surgery.Barrier.mem_roots.mp hV).2
    have hVdist : Metric.infDist c Mᶜ ≤ dist c (central V).val := hbar.2.1 V hV
    have hcmem : c ∈ Sublevel.piece c n B := Sublevel.piece_mem hltB
    have hpre : IsPreconnected (Sublevel.piece c n B) := isPreconnected_connectedComponentIn
    have hcont : ContinuousOn (fun w : ℂ => dist c w) (Sublevel.piece c n B) :=
      (continuous_const.dist continuous_id).continuousOn
    have hr_in : r ∈ Icc (dist c c) (dist c (central V).val) := by
      rw [dist_self]
      exact ⟨hr0.le, hrR₀.le.trans hVdist⟩
    obtain ⟨w, hw_piece, hw_eq⟩ := hpre.intermediate_value hcmem hVmem hcont hr_in
    refine ⟨w, ?_, hw_piece, Sublevel.piece_lt hw_piece⟩
    rwa [Metric.mem_sphere, dist_comm]
  refine ⟨hcross, fun hinf hinf0 C B K hC hB => ?_⟩
  have hdic := (hidden_infiniteReturns_inf_dyn_harnack_barrier_dichotomy hh hinf).2
  have hhalfB : ∀ C' ε' B' K' : ℝ, 1 ≤ C' → 0 < ε' → 0 < B' →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C' (n + 1) →
        1 ≤ ((n + 1 : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ∧
        ‖dyn c (n + 1)‖ < ε' ∧
        K' < Surgery.Barrier.total c (n + 1) B' ∧
        (Surgery.Barrier.roots c (n + 1) B').Nonempty ∧
        (∀ V ∈ Surgery.Barrier.roots c (n + 1) B',
          Metric.infDist c Mᶜ ≤ dist c (central V).val) ∧
        ¬(Sublevel.piece c (n + 1) B' ⊆ ball c (Metric.infDist c Mᶜ)) := by
    rcases hdic with ⟨η, hη, hlow_dyn, _, _⟩ | ⟨_, hB_branch⟩
    · exfalso
      obtain ⟨m, hm⟩ := hinf0 η hη
      linarith [hlow_dyn m]
    · exact hB_branch
  have hε_pos : 0 < B / Real.exp 1 := div_pos hB (Real.exp_pos 1)
  filter_upwards [hhalfB C (B / Real.exp 1) B K hC hε_pos hB] with n hn hLow
  obtain ⟨_, hlt_eps, hbarK, hroots_ne, hroots_ge, _⟩ := hn hLow
  have he_ltB : Real.exp 1 * ‖dyn c (n + 1)‖ < B := by
    have h1 := (lt_div_iff₀ (Real.exp_pos 1)).mp hlt_eps
    linarith
  have hltB : ‖dyn c (n + 1)‖ < B := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [norm_nonneg (dyn c (n + 1))]
  have hdyn_leC : ‖dyn c (n + 1)‖ ≤ C := hLow.bounded
  set A : ℝ := 2 * C * (((n + 1 : ℕ) : ℝ) + 1) ^ 3
  have hcube_ge1 : (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
  have hA_gt1 : 1 < A := by
    dsimp only [A]
    nlinarith
  have hfc : (((n + 1 : ℕ) : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ ≤ A := by
    dsimp only [A]
    have hcube_nn : 0 ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ 3 := by positivity
    nlinarith
  have hcore := (hidden_two_sided_cubic_harnack_and_sublevel_inradius_lock hh (n + 1) hA_gt1 hfc).2.2.2.2
    B he_ltB
  exact ⟨hcore.1, hcross (Nat.succ_pos n) hltB, hbarK, hroots_ne, hroots_ge⟩

/-- Original Theorem 3 (Cell 1 — Macroscopic-Window Cubic Harnack and `Sublevel.piece` Core on
ALL of `MacroscopicWindowPeer`, covering BOTH `StrictInterior` and `BoundaryHugging` without
`ThickAt`). -/
public theorem macroscopicWindowPeer_cubic_harnack_and_sublevel_core
    {c : ℂ} (hna : c ∉ attracting) (hmac : MacroscopicWindowPeer c) :
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      ∃ᶠ k in atTop,
        0 < r k ∧
        ∀ (i : ℕ), 2 * 10 ^ 24 * i ≤ period (U k) - 1 →
          ∀ {A : ℝ}, 1 < A → Real.exp 1 * ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ≤ A →
            (∀ z ∈ ball c ((2 * r k) / (1 + 2 * Real.log A)),
              ‖dyn z i‖ ≤ Real.exp 1 * ‖dyn c i‖) ∧
            (∀ B : ℝ, Real.exp 1 * ‖dyn c i‖ < B →
              ball c ((2 * r k) / (1 + 2 * Real.log A)) ⊆ Sublevel.piece c i B) := by
  obtain ⟨U, r, hr0, hper, hfreq⟩ :=
    macroscopicWindowPeer_margin_barrier_floor_and_multiplier_rate hna hmac
  refine ⟨U, r, hr0, hper, hfreq.mono fun k hk => ?_⟩
  obtain ⟨hrpos, hp2, _hprox1, _hprox2, _hdist, _hgain1, _hgain2, _hper_eq,
    _hgap, _hbar, hlow, _hrate⟩ := hk
  refine ⟨hrpos, fun i hi A hA hfc => ?_⟩
  have hi_le : i ≤ period (U k) - 1 := by omega
  have hpm1_pos : (0 : ℝ) < ((period (U k) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < period (U k) - 1 by omega)
  have hfrac_le1 : 2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hpm1_pos]
    exact_mod_cast hi
  have hexp_le : Real.exp (2 * 10 ^ 24 * (i : ℝ) / ((period (U k) - 1 : ℕ) : ℝ)) ≤
      Real.exp 1 := Real.exp_le_exp.mpr hfrac_le1
  have hlow_e : ∀ x ∈ ball c (2 * r k),
      1 ≤ (Real.exp 1 * ((i : ℝ) + 1) ^ 3) * ‖dyn x i‖ := by
    intro x hx
    have hstep := hlow x hx i hi_le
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
  set ρ : ℝ := (2 * r k) / (1 + 2 * Real.log A)
  have hρ_pos : 0 < ρ := div_pos (by positivity) hden_pos
  have hρ_lt : ρ < 2 * r k := div_lt_self (by positivity) hden_gt
  have hbd : ∀ z ∈ ball c ρ, ‖dyn z i‖ ≤ Real.exp 1 * ‖dyn c i‖ := by
    intro z hz
    have hz_big : z ∈ ball c (2 * r k) := Metric.ball_subset_ball hρ_lt.le hz
    have hdz : dist c z < ρ := by rwa [Metric.mem_ball, dist_comm] at hz
    have hcond : 2 * Real.log A * dist c z ≤ 2 * r k - dist c z := by
      have h1 := (lt_div_iff₀ hden_pos).mp hdz
      linarith
    exact Visits.compare_modulus (by positivity : 0 < 2 * r k)
      (by positivity : 0 < Real.exp 1 * ((i : ℝ) + 1) ^ 3) hA
      (fun x _ => dyn_analytic x i) hlow_e hfc hz_big hcond
  refine ⟨hbd, fun B hB => ?_⟩
  have hball_sub : ball c ρ ⊆ {x : ℂ | ‖dyn x i‖ < B} := fun z hz =>
    (hbd z hz).trans_lt hB
  exact (convex_ball c ρ).isPreconnected.subset_connectedComponentIn (mem_ball_self hρ_pos) hball_sub

/-- Original Theorem 4 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):
Equips Cells 4 & 5 on `Periods.hidden` pointwise with the logarithmic-core `Sublevel.piece`
inradius and sphere-crossing properties. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_cubic_harnack_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B)} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_hidden_margin_barrier_cells]
  have hcell4 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hgain, hpoly⟩
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hgain, hpoly,
        (hidden_sublevel_piece_sphere_crossing_and_halfB_logarithmic_core hh).1⟩
    · rintro ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hgain, hpoly, _⟩
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hgain, hpoly⟩
  have hcell5 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly⟩
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly,
        (hidden_sublevel_piece_sphere_crossing_and_halfB_logarithmic_core hh).1⟩
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, _⟩
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly⟩
  rw [hcell4, hcell5]

end

end MandelbrotArea.QuadTransferKoebeHiddenCubicHarnackBridge
