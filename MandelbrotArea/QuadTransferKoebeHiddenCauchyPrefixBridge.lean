module

public import MandelbrotArea.QuadTransferKoebeHiddenCubicHarnackBridge
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pass 140: Uniform All-Order Cauchy Bounds, Pointwise `Subexponential`, Unconditional Zero-Sum Signed-Prefix Lock on `Periods.hidden`, and Macroscopic-Window Barrier Escape & Sphere Crossing on Cell 1

Building directly on Pass 139 (`QuadTransferKoebeHiddenCubicHarnackBridge.lean`):

1. **Original Theorem 1 (`hidden_uniform_cauchy_all_orders_and_subexponential`):**
   Pointwise on EVERY `c ∈ Periods.hidden` (Cells 4 & 5, `R₀ := Metric.infDist c Mᶜ > 0`, no `ThickAt`):
   - `∀ k n : ℕ, ‖iteratedDeriv k (critical n) c‖ ≤ (k.factorial : ℝ) * 2 / R₀ ^ k`,
   - `∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / R₀`,
   - `R₀ ≤ 2`,
   - `Subexponential c` (pointwise on all of `Periods.hidden`, zero measure-theory loss).

2. **Original Theorem 2 (`hidden_signed_prefix_universal_bound_and_zero_sum_lock`):**
   Pointwise on EVERY `c ∈ Periods.hidden` (no `InfiniteReturns`, no `Expanding`, no `ThickAt`):
   - `∀ n : ℕ, dyn c n ≠ 0`,
   - `∀ n : ℕ, ‖dyn c n‖ * ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤ 2 / R₀`,
   - `∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0` (unconditional strengthening of
     `Expansion.cancellation` on `Periods.hidden` without `Expanding c`),
   - `Summable (fun j => (dyn c j)⁻¹) → (∑' j, (dyn c j)⁻¹) = 0`,
   - `∀ n : ℕ → ℕ, Tendsto (fun k => ‖dyn c (n k)‖) atTop atTop → Tendsto (fun k => ∑ j ∈ Finset.range (n k + 1), (dyn c j)⁻¹) atTop (𝓝 0)`.

3. **Original Theorem 3 (`macroscopicWindowPeer_barrier_escape_and_sphere_crossing`):**
   Pointwise on EVERY `c ∉ attracting` with `MacroscopicWindowPeer c` (all of Cell 1 — both
   `StrictInterior` and `BoundaryHugging`, without `ThickAt`):
   On infinitely many shrinking macroscopic windows `(U k, r k)` (`r k → 0`, `period (U k) → ∞`),
   for EVERY `i : ℕ` with `0 < i ≤ period (U k) - 1` and EVERY `B : ℝ` with `‖dyn c i‖ < B`:
   - `(Surgery.Barrier.roots c i B).Nonempty`,
   - `∀ V ∈ Surgery.Barrier.roots c i B, 4 * r k ≤ dist c (central V).val`,
   - `¬(Sublevel.piece c i B ⊆ ball c (4 * r k))`,
   - `∀ ρ ∈ Ioo (0 : ℝ) (4 * r k), ∃ w ∈ sphere c ρ, w ∈ Sublevel.piece c i B ∧ ‖dyn w i‖ < B`.

4. **Original Theorem 4 (`volume_infiniteReturns_eq_zero_iff_fivefold_cauchy_prefix_cells`):**
   Upgrades Pass 139's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   by equipping Cells 4 & 5 on `Periods.hidden` pointwise with `Subexponential c`,
   `∀ n, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ`, and
   `∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0`.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenCauchyPrefixBridge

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
open MandelbrotArea.QuadTransferKoebeHiddenCubicHarnackBridge

/-- Original Theorem 1 (Cells 4 & 5 — Uniform All-Order Cauchy Bounds, First-Derivative
Uniform Bound, Disk Radius Cap `R₀ ≤ 2`, and Pointwise `Subexponential c` on
`Periods.hidden`). -/
public theorem hidden_uniform_cauchy_all_orders_and_subexponential
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    (∀ k n : ℕ, ‖iteratedDeriv k (critical n) c‖ ≤
      (k.factorial : ℝ) * 2 / (Metric.infDist c Mᶜ) ^ k) ∧
    (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
    Metric.infDist c Mᶜ ≤ 2 ∧
    Subexponential c := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  set R₀ := Metric.infDist c Mᶜ
  have hcauchy_r : ∀ (k n : ℕ) (r : ℝ), 0 < r → r < R₀ →
      ‖iteratedDeriv k (critical n) c‖ ≤ (k.factorial : ℝ) * 2 / r ^ k := by
    intro k n r hr0 hrR₀
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (c := c) (R := r) (C := 2) k hr0 (critical_entire n).diffContOnCl
      (fun z hz => (hmax.2.2.1 z (Metric.sphere_subset_ball hrR₀ hz) n).2)
  have hcauchy : ∀ k n : ℕ, ‖iteratedDeriv k (critical n) c‖ ≤
      (k.factorial : ℝ) * 2 / R₀ ^ k := by
    intro k n
    have hcont : ContinuousAt (fun r : ℝ => (k.factorial : ℝ) * 2 / r ^ k) R₀ :=
      continuousAt_const.div (continuousAt_id.pow k) (pow_ne_zero k hR₀.ne')
    have htend : Tendsto (fun r : ℝ => (k.factorial : ℝ) * 2 / r ^ k) (𝓝[<] R₀)
        (𝓝 ((k.factorial : ℝ) * 2 / R₀ ^ k)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[<] R₀, ‖iteratedDeriv k (critical n) c‖ ≤ (k.factorial : ℝ) * 2 / r ^ k := by
      filter_upwards [Ioo_mem_nhdsLT hR₀] with r ⟨hr0, hrR₀⟩
      exact hcauchy_r k n r hr0 hrR₀
    exact ge_of_tendsto htend hev
  have hderiv : ∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / R₀ := by
    intro n
    have h1 := hcauchy 1 n
    simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] using h1
  have hR₀_le2 : R₀ ≤ 2 := by
    have h0 := hderiv 0
    have hd0 : deriv (critical 0) c = 1 := by
      change deriv (fun z : ℂ => z) c = 1
      exact congrFun deriv_id'' c
    rw [hd0, norm_one, le_div_iff₀ hR₀, one_mul] at h0
    exact h0
  have hsubexp : Subexponential c := by
    intro k b hb
    have hb0 : 0 < b := zero_lt_one.trans hb
    have hinv_lt : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
    have hlim : Tendsto (fun n : ℕ => ((k.factorial : ℝ) * 2 / R₀ ^ k) * (b⁻¹) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb0.le) hinv_lt).const_mul
          ((k.factorial : ℝ) * 2 / R₀ ^ k)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_right (hcauchy k n) (pow_nonneg (inv_nonneg.mpr hb0.le) n)
  exact ⟨hcauchy, hderiv, hR₀_le2, hsubexp⟩

/-- Original Theorem 2 (Cells 4 & 5 — Universal Signed-Prefix Bound and Unconditional
Zero-Sum Lock on `Periods.hidden`, with NO `InfiniteReturns`, `Expanding`, or `ThickAt`
required). -/
public theorem hidden_signed_prefix_universal_bound_and_zero_sum_lock
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    (∀ n : ℕ, dyn c n ≠ 0) ∧
    (∀ n : ℕ, ‖dyn c n‖ * ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤
      2 / Metric.infDist c Mᶜ) ∧
    (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
    (Summable (fun j => (dyn c j)⁻¹) → (∑' j, (dyn c j)⁻¹) = 0) ∧
    (∀ n : ℕ → ℕ, Tendsto (fun k => ‖dyn c (n k)‖) atTop atTop →
      Tendsto (fun k => ∑ j ∈ Finset.range (n k + 1), (dyn c j)⁻¹) atTop (𝓝 0)) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hderiv := (hidden_uniform_cauchy_all_orders_and_subexponential hh).2.1
  have hnz : ∀ n : ℕ, dyn c n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      change (1 : ℂ) ≠ 0
      exact one_ne_zero
    | succ n ih =>
      rw [dyn_succ]
      have hcrit : critical n c ≠ 0 := (hmax.2.2.1 c (mem_ball_self hR₀) n).1
      exact mul_ne_zero (mul_ne_zero two_ne_zero hcrit) ih
  have hprod_bd : ∀ n : ℕ, ‖dyn c n‖ * ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤
      2 / Metric.infDist c Mᶜ := by
    intro n
    rw [← derivative_ratio hnz n, norm_div]
    have hd_pos : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (hnz n)
    rw [mul_div_cancel₀ _ hd_pos.ne']
    exact hderiv n
  have hsubseq_zero : ∀ n : ℕ → ℕ, Tendsto (fun k => ‖dyn c (n k)‖) atTop atTop →
      Tendsto (fun k => ∑ j ∈ Finset.range (n k + 1), (dyn c j)⁻¹) atTop (𝓝 0) := by
    intro n hinf_dyn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun k => (2 / Metric.infDist c Mᶜ) / ‖dyn c (n k)‖) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hinf_dyn
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
    have hd_pos : 0 < ‖dyn c (n k)‖ := norm_pos_iff.mpr (hnz (n k))
    rw [le_div_iff₀ hd_pos, mul_comm]
    exact hprod_bd (n k)
  have hhasSum_zero : ∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0 := by
    intro s hs
    have hterm0 : Tendsto (fun j : ℕ => (dyn c j)⁻¹) atTop (𝓝 0) :=
      hs.summable.tendsto_atTop_zero
    have hnorm_inv0 : Tendsto (fun j : ℕ => (‖dyn c j‖)⁻¹) atTop (𝓝 0) := by
      simpa only [norm_inv, norm_zero] using hterm0.norm
    have hdyn_inf : Tendsto (fun j : ℕ => ‖dyn c j‖) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro K
      have hpos : 0 < (max 1 K)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 K))
      filter_upwards [hnorm_inv0.eventually (gt_mem_nhds hpos)] with j hj
      have hd_pos : 0 < ‖dyn c j‖ := norm_pos_iff.mpr (hnz j)
      have hmax_pos : 0 < max 1 K := lt_of_lt_of_le zero_lt_one (le_max_left 1 K)
      have hge : max 1 K < ‖dyn c j‖ := by
        rw [inv_lt_inv₀ hd_pos hmax_pos] at hj
        exact hj
      exact le_trans (le_max_right 1 K) hge.le
    have hsum0 : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹) atTop (𝓝 0) :=
      hsubseq_zero id hdyn_inf
    have hsum_s : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹) atTop (𝓝 s) :=
      hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hsum_s hsum0
  have htsum_zero : Summable (fun j => (dyn c j)⁻¹) → (∑' j, (dyn c j)⁻¹) = 0 :=
    fun hsum => hhasSum_zero _ hsum.hasSum
  exact ⟨hnz, hprod_bd, hhasSum_zero, htsum_zero, hsubseq_zero⟩

/-- Original Theorem 3 (Cell 1 — Macroscopic-Window `Surgery.Barrier` Escape and
`Sublevel.piece` Sphere Crossing on ALL of `MacroscopicWindowPeer`, covering BOTH
`StrictInterior` and `BoundaryHugging` without `ThickAt`). -/
public theorem macroscopicWindowPeer_barrier_escape_and_sphere_crossing
    {c : ℂ} (hna : c ∉ attracting) (hmac : MacroscopicWindowPeer c) :
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      ∃ᶠ k in atTop,
        0 < r k ∧
        ∀ {i : ℕ} {B : ℝ}, 0 < i → i ≤ period (U k) - 1 → ‖dyn c i‖ < B →
          (Surgery.Barrier.roots c i B).Nonempty ∧
          (∀ V ∈ Surgery.Barrier.roots c i B, 4 * r k ≤ dist c (central V).val) ∧
          ¬(Sublevel.piece c i B ⊆ ball c (4 * r k)) ∧
          (∀ ρ ∈ Ioo (0 : ℝ) (4 * r k),
            ∃ w ∈ sphere c ρ, w ∈ Sublevel.piece c i B ∧ ‖dyn w i‖ < B) := by
  obtain ⟨U, r, hwin, hr0, hper, hfreq⟩ := hmac
  refine ⟨U, r, hr0, hper, (hfreq.and_eventually hwin).mono fun k ⟨⟨hrpos, hdist⟩, hwk⟩ => ?_⟩
  have hcl : Schottky.clear c (4 * r k) (period (U k) - 1) := by
    intro t ht j hj
    have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
      rw [Metric.mem_ball] at ht ⊢
      have htri := dist_triangle t c (central (U k)).val
      linarith
    exact hwk.free t ht_in j hj
  refine ⟨hrpos, fun {i B} hi_pos hi_le hltB => ?_⟩
  have hrad := Surgery.Barrier.radial hna hi_pos hltB
  have hne : (Surgery.Barrier.roots c i B).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.prod_empty, one_mul] at hrad
    linarith
  have hroots_ge : ∀ V ∈ Surgery.Barrier.roots c i B, 4 * r k ≤ dist c (central V).val := by
    intro V hV
    have hperV : period V ≤ i := (Surgery.Barrier.mem_roots.mp hV).1
    exact Surgery.Threshold.away hcl (hperV.trans hi_le)
  have hescape : ¬(Sublevel.piece c i B ⊆ ball c (4 * r k)) := by
    intro hsub
    obtain ⟨V, hV⟩ := hne
    have hVpiece : (central V).val ∈ Sublevel.piece c i B :=
      (Surgery.Barrier.mem_roots.mp hV).2
    have hVball : (central V).val ∈ ball c (4 * r k) := hsub hVpiece
    rw [Metric.mem_ball, dist_comm] at hVball
    linarith [hroots_ge V hV]
  have hcross : ∀ ρ ∈ Ioo (0 : ℝ) (4 * r k),
      ∃ w ∈ sphere c ρ, w ∈ Sublevel.piece c i B ∧ ‖dyn w i‖ < B := by
    intro ρ ⟨hρ0, hρ4⟩
    obtain ⟨V, hV⟩ := hne
    have hVmem : (central V).val ∈ Sublevel.piece c i B :=
      (Surgery.Barrier.mem_roots.mp hV).2
    have hVdist : 4 * r k ≤ dist c (central V).val := hroots_ge V hV
    have hcmem : c ∈ Sublevel.piece c i B := Sublevel.piece_mem hltB
    have hpre : IsPreconnected (Sublevel.piece c i B) := isPreconnected_connectedComponentIn
    have hcont : ContinuousOn (fun w : ℂ => dist c w) (Sublevel.piece c i B) :=
      (continuous_const.dist continuous_id).continuousOn
    have hρ_in : ρ ∈ Icc (dist c c) (dist c (central V).val) := by
      rw [dist_self]
      exact ⟨hρ0.le, hρ4.le.trans hVdist⟩
    obtain ⟨w, hw_piece, hw_eq⟩ := hpre.intermediate_value hcmem hVmem hcont hρ_in
    refine ⟨w, ?_, hw_piece, Sublevel.piece_lt hw_piece⟩
    rwa [Metric.mem_sphere, dist_comm]
  exact ⟨hne, hroots_ge, hescape, hcross⟩

/-- Original Theorem 4 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):
Equips Cells 4 & 5 on `Periods.hidden` pointwise with `Subexponential c`, uniform
first-derivative bound `‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ`, and the
unconditional zero-sum signed-prefix lock. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_cauchy_prefix_cells :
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
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0)} = 0 ∧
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
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0)} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_cubic_harnack_cells]
  have hcell4 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧ ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hgain, hpoly, hcross⟩
      have hcauchy := hidden_uniform_cauchy_all_orders_and_subexponential hh
      have hpref := hidden_signed_prefix_universal_bound_and_zero_sum_lock hh
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hgain, hpoly, hcross,
        hcauchy.2.2.2, hcauchy.2.1, hpref.2.2.1⟩
    · rintro ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hgain, hpoly, hcross, _, _, _⟩
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hgain, hpoly, hcross⟩
  have hcell5 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B)} =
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
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross⟩
      have hcauchy := hidden_uniform_cauchy_all_orders_and_subexponential hh
      have hpref := hidden_signed_prefix_universal_bound_and_zero_sum_lock hh
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross,
        hcauchy.2.2.2, hcauchy.2.1, hpref.2.2.1⟩
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, _, _, _⟩
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross⟩
  rw [hcell4, hcell5]

end

end MandelbrotArea.QuadTransferKoebeHiddenCauchyPrefixBridge
