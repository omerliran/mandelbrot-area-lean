module

public import MandelbrotArea.QuadTransferKoebeHiddenSqueezeWeightBridge
public import MandelbrotArea.SummableTransversality
public import MandelbrotArea.NonrecurrentNull
public import MandelbrotArea.SurgeryBarrierChart
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 142: Universal Jacobian Floor, Pointwise Non-Summability / Non-Expansion / Non-Nonrecurrence on `Periods.hidden`, and Global Logarithmic `Surgery.Barrier.total` Lower Bounds on Cells 1, 4, and 5

Building directly on Pass 141 (`QuadTransferKoebeHiddenSqueezeWeightBridge.lean`):

1. **Original Theorem 1 (`jac_ge_one_eighth`):**
   For every hyperbolic component `V : ↑components`, `1 / 8 ≤ jac V` (from the Koebe ball
   `ball (central V).val (1 / (4 * jac V)) ⊆ V.val ⊆ M ⊆ closedBall 0 2`).

2. **Original Theorem 2 (`hidden_not_summable_not_expanding_not_nonrecurrent_and_sublinear_dyn`):**
   Pointwise on EVERY `c ∈ Periods.hidden` (Cells 4 & 5, no `InfiniteReturns`, no `ThickAt`):
   - `¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖)` (fusing `SummableOrbit.nonvanish` with Pass 140's
     unconditional zero-sum signed-prefix lock),
   - `Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (‖dyn c n‖)⁻¹) atTop atTop`,
   - `¬ Expanding c` (pointwise strengthening of `SummableOrbit.ae_no_expansion` on `Periods.hidden`),
   - `¬ Nonrecurrent c` (pointwise strengthening of `NonrecurrentNull.nonrecurrent_null`:
     `Periods.hidden ∩ {c | Nonrecurrent c} = ∅`),
   - `∀ (α C : ℝ), 1 < α → 0 < C → ∃ᶠ n in atTop, ‖dyn c n‖ < C * ((n : ℝ) + 1) ^ α`,
   - and the same non-summability, non-expansion, and non-nonrecurrence across the entire open
     maximal disk `ball c (Metric.infDist c Mᶜ)`.

3. **Original Theorem 3 (`hidden_global_barrier_total_log_lower_bound`):**
   Pointwise on EVERY `c ∈ Periods.hidden` (`R₀ := Metric.infDist c Mᶜ > 0`):
   for every `n > 0` and every `B : ℝ` with `‖dyn c n‖ < B`:
   - `∀ V ∈ Surgery.Barrier.roots c n B, R₀ / 8 ≤ dist c (central V).val * jac V`,
   - `Real.sqrt (R₀ / 8) * Real.log (B / ‖dyn c n‖) ≤ 2 * Surgery.Barrier.total c n B`.

4. **Original Theorem 4 (`macroscopicWindowPeer_barrier_total_log_lower_bound`):**
   Pointwise on EVERY `c ∉ attracting` with `MacroscopicWindowPeer c` (all of Cell 1 — both
   `StrictInterior` and `BoundaryHugging`, no `ThickAt`):
   on infinitely many shrinking windows `(U k, r k)`, for every `0 < i ≤ period (U k) - 1`
   and every `B : ℝ` with `‖dyn c i‖ < B`:
   - `∀ V ∈ Surgery.Barrier.roots c i B, r k / 2 ≤ dist c (central V).val * jac V`,
   - `Real.sqrt (r k / 2) * Real.log (B / ‖dyn c i‖) ≤ 2 * Surgery.Barrier.total c i B`.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_hidden_nonsummable_cells`):**
   Upgrades Pass 141's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   by equipping Cells 4 & 5 pointwise with `¬ Summable (fun n => ‖(dyn c n)⁻¹‖)`,
   `¬ Expanding c`, `¬ Nonrecurrent c`, and the global logarithmic `Surgery.Barrier.total` floor.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenNonSummableBarrierBridge

noncomputable section

open scoped Topology Real ENNReal Classical
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Recurrence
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
open MandelbrotArea.QuadTransferKoebeHiddenSqueezeWeightBridge

/-- Original Theorem 1 (Universal Hyperbolic-Component Jacobian Floor):
Every hyperbolic component `V : ↑components` satisfies `1 / 8 ≤ jac V`, because its Koebe ball
`ball (central V).val (1 / (4 * jac V))` lies inside `V.val ⊆ attracting ⊆ M ⊆ closedBall 0 2`. -/
public theorem jac_ge_one_eighth (V : ↑components) : (1 : ℝ) / 8 ≤ jac V := by
  by_contra hlt
  push Not at hlt
  have hjpos : 0 < jac V := jac_pos V
  have hrad_gt2 : (2 : ℝ) < 1 / (4 * jac V) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * jac V)]
    linarith
  let r : ℝ := (2 + 1 / (4 * jac V)) / 2
  have hr_gt2 : (2 : ℝ) < r := by dsimp [r]; linarith
  have hr_lt : r < 1 / (4 * jac V) := by dsimp [r]; linarith
  set a : ℂ := (central V).val
  have hball_sub : ball a (1 / (4 * jac V)) ⊆ M := fun z hz => by
    have hzA : z ∈ attracting := by
      rw [← components_cover]
      exact Set.mem_iUnion.mpr ⟨V, (center_estimate V).1 hz⟩
    exact all_subset hzA
  have hnorm_le2 : ∀ z ∈ ball a (1 / (4 * jac V)), ‖z‖ ≤ 2 := fun z hz => by
    have hbd := critical_bound (hball_sub hz) 0
    simpa [critical] using hbd
  have hz1_mem : a + (r : ℂ) ∈ ball a (1 / (4 * jac V)) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact hr_lt
  have hz2_mem : a - (r : ℂ) ∈ ball a (1 / (4 * jac V)) := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact hr_lt
  have h1 : ‖a + (r : ℂ)‖ ≤ 2 := hnorm_le2 _ hz1_mem
  have h2 : ‖a - (r : ℂ)‖ ≤ 2 := hnorm_le2 _ hz2_mem
  have htri : ‖(2 * r : ℂ)‖ ≤ ‖a + (r : ℂ)‖ + ‖a - (r : ℂ)‖ := by
    have heq : (2 * r : ℂ) = (a + (r : ℂ)) - (a - (r : ℂ)) := by ring
    rw [heq]
    exact norm_sub_le _ _
  have hnorm2r : ‖(2 * r : ℂ)‖ = 2 * r := by
    rw [show (2 * r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  linarith

/-- Original Theorem 2 (Cells 4 & 5 — Pointwise Non-Summability, Divergence of the Inverse-Derivative
Sum, Non-Expansion, Non-Nonrecurrence, and Superlinear Dynamical-Derivative Obstruction on ALL of
`Periods.hidden` and its maximal disk `ball c (Metric.infDist c Mᶜ)`):
Fuses `SummableOrbit.nonvanish` with Pass 140's `hidden_signed_prefix_universal_bound_and_zero_sum_lock`. -/
public theorem hidden_not_summable_not_expanding_not_nonrecurrent_and_sublinear_dyn
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (‖dyn c n‖)⁻¹) atTop atTop ∧
    ¬ Expanding c ∧
    ¬ Nonrecurrent c ∧
    (∀ (α C : ℝ), 1 < α → 0 < C → ∃ᶠ n in atTop, ‖dyn c n‖ < C * ((n : ℝ) + 1) ^ α) ∧
    (∀ w ∈ ball c (Metric.infDist c Mᶜ),
      ¬ Summable (fun n : ℕ => ‖(dyn w n)⁻¹‖) ∧ ¬ Expanding w ∧ ¬ Nonrecurrent w) := by
  have hcore : ∀ {x : ℂ}, x ∈ Periods.hidden →
      ¬ Summable (fun n : ℕ => ‖(dyn x n)⁻¹‖) ∧ ¬ Expanding x ∧ ¬ Nonrecurrent x := by
    intro x hx
    have hpref := hidden_signed_prefix_universal_bound_and_zero_sum_lock hx
    have hnz : ∀ n : ℕ, dyn x n ≠ 0 := hpref.1
    have htsum0 : Summable (fun j : ℕ => (dyn x j)⁻¹) → (∑' j : ℕ, (dyn x j)⁻¹) = 0 :=
      hpref.2.2.2.1
    have hnot_sum : ¬ Summable (fun n : ℕ => ‖(dyn x n)⁻¹‖) := by
      intro hs
      have hnv : (∑' n : ℕ, (dyn x n)⁻¹) ≠ 0 :=
        SummableOrbit.nonvanish x (interior_subset hx.1) hnz hs
      exact hnv (htsum0 hs.of_norm)
    have hnot_exp : ¬ Expanding x := by
      rintro ⟨b, hb, hev⟩
      apply hnot_sum
      have hinv_lt : (b⁻¹ : ℝ) < 1 := inv_lt_one_of_one_lt₀ hb
      have hinv_nn : (0 : ℝ) ≤ b⁻¹ := by positivity
      have hgeom : Summable (fun n : ℕ => (b⁻¹) ^ n) :=
        summable_geometric_of_lt_one hinv_nn hinv_lt
      refine Summable.of_norm_bounded_eventually hgeom ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hev] with n hn
      have hbn_pos : (0 : ℝ) < b ^ n := pow_pos (by linarith) n
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv, inv_pow]
      exact inv_anti₀ hbn_pos hn
    have hnot_nonrec : ¬ Nonrecurrent x := fun hnr => hnot_exp hnr.expanding
    exact ⟨hnot_sum, hnot_exp, hnot_nonrec⟩
  have ⟨hnot_sum, hnot_exp, hnot_nonrec⟩ := hcore hh
  have hdiv : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (‖dyn c n‖)⁻¹) atTop atTop := by
    have hnot_sum' : ¬ Summable (fun n : ℕ => (‖dyn c n‖)⁻¹) := by
      simpa only [norm_inv] using hnot_sum
    exact not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by positivity) |>.mp hnot_sum'
  have hsublin : ∀ (α C : ℝ), 1 < α → 0 < C →
      ∃ᶠ n in atTop, ‖dyn c n‖ < C * ((n : ℝ) + 1) ^ α := by
    intro α C hα hC
    by_contra hnot_freq
    rw [Filter.not_frequently] at hnot_freq
    apply hnot_sum
    have hp : Summable (fun n : ℕ => C⁻¹ * (((n : ℝ) + 1) ^ α)⁻¹) := by
      have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ α)⁻¹) := by
        have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ α)⁻¹) :=
          Real.summable_nat_rpow_inv.mpr hα
        exact (summable_nat_add_iff 1).mpr hbase |>.congr fun n => by push_cast; rfl
      exact h1.mul_left C⁻¹
    refine Summable.of_norm_bounded_eventually hp ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hnot_freq] with n hn
    push Not at hn
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv]
    have hpos : 0 < C * ((n : ℝ) + 1) ^ α := by positivity
    calc (‖dyn c n‖)⁻¹ ≤ (C * ((n : ℝ) + 1) ^ α)⁻¹ := inv_anti₀ hpos hn
      _ = C⁻¹ * (((n : ℝ) + 1) ^ α)⁻¹ := mul_inv _ _
  have hball : ∀ w ∈ ball c (Metric.infDist c Mᶜ),
      ¬ Summable (fun n : ℕ => ‖(dyn w n)⁻¹‖) ∧ ¬ Expanding w ∧ ¬ Nonrecurrent w := by
    intro w hw
    have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
    exact hcore (hmax.2.1 hw)
  exact ⟨hnot_sum, hdiv, hnot_exp, hnot_nonrec, hsublin, hball⟩

/-- Original Theorem 3 (Cells 4 & 5 — Global Logarithmic `Surgery.Barrier.total` Lower Bound on
ALL of `Periods.hidden`):
Combines `jac_ge_one_eighth`, Pass 138's `R₀ ≤ dist c (central V).val`, and
`Surgery.Barrier.contact`. -/
public theorem hidden_global_barrier_total_log_lower_bound
    {c : ℂ} (hh : c ∈ Periods.hidden) {n : ℕ} {B : ℝ}
    (hn : 0 < n) (hlt : ‖dyn c n‖ < B) :
    (∀ V ∈ Surgery.Barrier.roots c n B,
      Metric.infDist c Mᶜ / 8 ≤ dist c (central V).val * jac V) ∧
    Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
      2 * Surgery.Barrier.total c n B := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hna : c ∉ attracting := fun hA => hh.2 (subset_closure hA)
  have hbar_lock := hidden_proximity_gain_and_barrier_escape_lock hh
  have hfar : ∀ V ∈ Surgery.Barrier.roots c n B,
      Metric.infDist c Mᶜ ≤ dist c (central V).val :=
    (hbar_lock.2.2.2 hn hlt).2.1
  have hprod : ∀ V ∈ Surgery.Barrier.roots c n B,
      Metric.infDist c Mᶜ / 8 ≤ dist c (central V).val * jac V := by
    intro V hV
    have h1 : Metric.infDist c Mᶜ ≤ dist c (central V).val := hfar V hV
    have h2 : (1 : ℝ) / 8 ≤ jac V := jac_ge_one_eighth V
    calc Metric.infDist c Mᶜ / 8
        = Metric.infDist c Mᶜ * (1 / 8) := by ring
      _ ≤ dist c (central V).val * jac V :=
          mul_le_mul h1 h2 (by norm_num) dist_nonneg
  have hlog : Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
      2 * Surgery.Barrier.total c n B := by
    by_contra hlt_tot
    push Not at hlt_tot
    have ht_pos : 0 < Real.sqrt (Metric.infDist c Mᶜ / 8) :=
      Real.sqrt_pos.mpr (by positivity)
    obtain ⟨V, hV, hVlt⟩ := Surgery.Barrier.contact hna hn hlt ht_pos hlt_tot
    rw [Real.sq_sqrt (by positivity : 0 ≤ Metric.infDist c Mᶜ / 8)] at hVlt
    exact (hprod V hV).not_gt hVlt
  exact ⟨hprod, hlog⟩

/-- Original Theorem 4 (Cell 1 — Shrinking-Window Logarithmic `Surgery.Barrier.total` Lower Bound
on `MacroscopicWindowPeer`, without `ThickAt`):
Combines `jac_ge_one_eighth`, Pass 140's `4 * r k ≤ dist c (central V).val`, and
`Surgery.Barrier.contact`. -/
public theorem macroscopicWindowPeer_barrier_total_log_lower_bound
    {c : ℂ} (hna : c ∉ attracting) (hmac : MacroscopicWindowPeer c) :
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      ∃ᶠ k in atTop,
        0 < r k ∧
        ∀ {i : ℕ} {B : ℝ}, 0 < i → i ≤ period (U k) - 1 → ‖dyn c i‖ < B →
          (∀ V ∈ Surgery.Barrier.roots c i B,
            r k / 2 ≤ dist c (central V).val * jac V) ∧
          Real.sqrt (r k / 2) * Real.log (B / ‖dyn c i‖) ≤
            2 * Surgery.Barrier.total c i B := by
  obtain ⟨U, r, hr0, hper, hfreq⟩ :=
    macroscopicWindowPeer_barrier_escape_and_sphere_crossing hna hmac
  refine ⟨U, r, hr0, hper, hfreq.mono fun k ⟨hrpos, hk⟩ => ⟨hrpos, fun {i B} hi_pos hi_le hlt => ?_⟩⟩
  have hfar : ∀ V ∈ Surgery.Barrier.roots c i B, 4 * r k ≤ dist c (central V).val :=
    (hk hi_pos hi_le hlt).2.1
  have hprod : ∀ V ∈ Surgery.Barrier.roots c i B,
      r k / 2 ≤ dist c (central V).val * jac V := by
    intro V hV
    have h1 : 4 * r k ≤ dist c (central V).val := hfar V hV
    have h2 : (1 : ℝ) / 8 ≤ jac V := jac_ge_one_eighth V
    calc r k / 2
        = (4 * r k) * (1 / 8) := by ring
      _ ≤ dist c (central V).val * jac V :=
          mul_le_mul h1 h2 (by norm_num) dist_nonneg
  have hlog : Real.sqrt (r k / 2) * Real.log (B / ‖dyn c i‖) ≤
      2 * Surgery.Barrier.total c i B := by
    by_contra hlt_tot
    push Not at hlt_tot
    have ht_pos : 0 < Real.sqrt (r k / 2) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨V, hV, hVlt⟩ := Surgery.Barrier.contact hna hi_pos hlt ht_pos hlt_tot
    rw [Real.sq_sqrt (by positivity : 0 ≤ r k / 2)] at hVlt
    exact (hprod V hV).not_gt hVlt
  exact ⟨hprod, hlog⟩

/-- Original Theorem 5 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):
Equips Cells 4 & 5 on `Periods.hidden` pointwise with `¬ Summable (fun n => ‖(dyn c n)⁻¹‖)`,
`¬ Expanding c`, `¬ Nonrecurrent c`, and the global logarithmic `Surgery.Barrier.total` floor. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_hidden_nonsummable_cells :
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
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B)} = 0 ∧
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
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B)} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_hidden_squeeze_cells]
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
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖)} =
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
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr⟩
      have hns := hidden_not_summable_not_expanding_not_nonrecurrent_and_sublinear_dyn hh
      exact ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns.1, hns.2.2.1, hns.2.2.2.1,
        fun hn hlt => (hidden_global_barrier_total_log_lower_bound hh hn hlt).2⟩
    · rintro ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        _, _, _, _⟩
      exact ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr⟩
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
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖)} =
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
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr⟩
      have hns := hidden_not_summable_not_expanding_not_nonrecurrent_and_sublinear_dyn hh
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns.1, hns.2.2.1, hns.2.2.2.1,
        fun hn hlt => (hidden_global_barrier_total_log_lower_bound hh hn hlt).2⟩
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        _, _, _, _⟩
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr⟩
  rw [hcell4, hcell5]

end

end MandelbrotArea.QuadTransferKoebeHiddenNonSummableBarrierBridge
