module

public import MandelbrotArea.QuadTransferKoebeParabolaLayerHiddenBridge
public import MandelbrotArea.SurgeryWideFlatInitial
public import MandelbrotArea.SurgeryHorizonCoverage
public import MandelbrotArea.SurgeryCircuitDegree
public import MandelbrotArea.SurgeryCircuitCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 152: `Periods.hidden` Iterated `Parabola.Step` Descent Chain (Summable Step-Loss &
# `jac → ∞`), `Surgery.WideFlat` Fixed-Gain `Initial` Lock, and Universal `Surgery.Horizon` +
# `Surgery.Circuit.degree` Blowup Across All 5 Cells

This bridge establishes four original locks across the 5 remaining open cells of
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0`:

1. **`Periods.hidden` Iterated `Parabola.Step` Descent Chain (Cells 4 & 5, No `Visits.Low` & No `¬Ample`):**
   Iterating Pass 151's `hidden_parabola_boundary_step_and_reach_gap_lock` at scale
   `T(H) = dist c (central H).val - R₀ > 0` from ANY starting hyperbolic component `H₀` produces an
   infinite strictly-descending chain `H : ℕ → ↑components` with `H 0 = H₀`, `R₀ < dist c (central (H k))`,
   `Surgery.Parabola.Step c (H k) (H (k + 1)) (dist c (central (H k)).val - R₀)`, pairwise distinct
   components, telescoping summable step-loss
   `Summable (fun k => (Surgery.Edge.radius (H k)) ^ 2 / (1024 * (dist c (central (H k)).val - R₀)))`,
   `Tendsto (fun k => Surgery.Edge.radius (H k)) atTop (𝓝 0)`, and
   `Tendsto (fun k => jac (H k)) atTop atTop`.

2. **`Surgery.WideFlat` Fixed-Gain `LocalCubic.Target.Initial` & `Return` Dichotomy (All 5 Cells):**
   Packages `Surgery.WideFlat.alternative`, `Surgery.WideFlat.initial`, and `Surgery.WideFlat.weak`.

3. **Universal `Surgery.Horizon` Dichotomy & `Surgery.Circuit.degree` Blowup (All 5 Cells):**
   Packages `Surgery.Horizon.obstruction`, `Surgery.Circuit.obstruction`, and
   `Surgery.Circuit.radial_obstruction` across all 5 cells.

4. **Upgraded Exact 5-Cell Reduction:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_parabola_layer_hidden_cells` to
   `volume_infiniteReturns_eq_zero_iff_fivefold_hidden_descent_horizon_circuit_cells`.
-/

open scoped Topology Real ENNReal Classical
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Univalent
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Ramified.Landing.FullPull
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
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
open MandelbrotArea.QuadTransferKoebeHiddenNonSummableBarrierBridge
open MandelbrotArea.QuadTransferKoebeHiddenAnnularShellBridge
open MandelbrotArea.QuadTransferKoebeHiddenDynPrefixPigeonholeBridge
open MandelbrotArea.QuadTransferKoebeHiddenCancelledPinchBridge
open MandelbrotArea.QuadTransferKoebeCrowdClusterPrefixBridge
open MandelbrotArea.QuadTransferKoebeShieldedWindowDensityBridge
open MandelbrotArea.QuadTransferKoebeApproachMarginGainBridge
open MandelbrotArea.QuadTransferKoebeFiniteSheetGainLowBridge
open MandelbrotArea.QuadTransferKoebeBlocksCascadeDoublingBridge
open MandelbrotArea.QuadTransferKoebeParabolaLayerHiddenBridge

namespace MandelbrotArea.QuadTransferKoebeHiddenDescentHorizonCircuitBridge
noncomputable section

/-- Original Theorem 1 (`Periods.hidden` Iterated `Parabola.Step` Descent Chain — Cells 4 & 5,
No `Visits.Low` & No `¬Ample`):
On every `c ∈ Periods.hidden`, there exists `R₀ > 0` (`∀ H, R₀ < dist c (central H).val`) such that
from EVERY starting hyperbolic component `H₀ : ↑components`, there exists an infinite strictly
descending chain `H : ℕ → ↑components` (`H 0 = H₀`) satisfying:
- `Surgery.Parabola.Step c (H k) (H (k + 1)) (dist c (central (H k)).val - R₀)` for all `k`;
- strictly decreasing distances `dist c (central (H (k + 1))).val < dist c (central (H k)).val`;
- summable step-loss `Summable (fun k => (Surgery.Edge.radius (H k)) ^ 2 / (1024 * (dist c (central (H k)).val - R₀)))`;
- `Tendsto (fun k => Surgery.Edge.radius (H k)) atTop (𝓝 0)` and `Tendsto (fun k => jac (H k)) atTop atTop`. -/
public theorem hidden_iterated_parabola_descent_chain
    {c : ℂ} (hh : c ∈ Periods.hidden) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
      ∀ H₀ : ↑components, ∃ H : ℕ → ↑components,
        H 0 = H₀ ∧
        (∀ k : ℕ, Surgery.Parabola.Step c (H k) (H (k + 1)) (dist c (central (H k)).val - R₀)) ∧
        (∀ k : ℕ, dist c (central (H (k + 1))).val < dist c (central (H k)).val) ∧
        Summable (fun k : ℕ =>
          (Surgery.Edge.radius (H k)) ^ 2 / (1024 * (dist c (central (H k)).val - R₀))) ∧
        Tendsto (fun k : ℕ => Surgery.Edge.radius (H k)) atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ => jac (H k)) atTop atTop := by
  obtain ⟨R₀, hR₀, hstrict, hstep, _⟩ := hidden_parabola_boundary_step_and_reach_gap_lock hh
  refine ⟨R₀, hR₀, hstrict, fun H₀ => ?_⟩
  have hnext_ex : ∀ V : ↑components, ∃ G : ↑components,
      Surgery.Parabola.Step c V G (dist c (central V).val - R₀) := fun V => by
    have hgap : 0 < dist c (central V).val - R₀ := sub_pos.mpr (hstrict V)
    exact hstep V (dist c (central V).val - R₀) (by linarith)
  let next : ↑components → ↑components := fun V => (hnext_ex V).choose
  have hnext : ∀ V : ↑components,
      Surgery.Parabola.Step c V (next V) (dist c (central V).val - R₀) :=
    fun V => (hnext_ex V).choose_spec
  let H : ℕ → ↑components := Nat.rec H₀ (fun _ V => next V)
  have hHstep : ∀ k : ℕ,
      Surgery.Parabola.Step c (H k) (H (k + 1)) (dist c (central (H k)).val - R₀) :=
    fun k => hnext (H k)
  let loss : ℕ → ℝ := fun k =>
    (Surgery.Edge.radius (H k)) ^ 2 / (1024 * (dist c (central (H k)).val - R₀))
  have hloss_pos : ∀ k : ℕ, 0 < loss k := fun k => by
    have hr : 0 < Surgery.Edge.radius (H k) := Surgery.Edge.pos (H k)
    have hgap : 0 < dist c (central (H k)).val - R₀ := sub_pos.mpr (hstrict (H k))
    dsimp [loss]
    positivity
  have hdec : ∀ k : ℕ, dist c (central (H (k + 1))).val < dist c (central (H k)).val := fun k => by
    have hgain := (hHstep k).gain
    have hl := hloss_pos k
    dsimp [loss] at hl
    linarith
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, loss k ≤ dist c (central H₀).val - R₀ := by
    intro N
    have htele : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, loss k ≤ dist c (central (H 0)).val - dist c (central (H n)).val := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hgain := (hHstep n).gain
        dsimp [loss]
        linarith
    have hN := htele N
    change ∑ k ∈ Finset.range N, loss k ≤ dist c (central H₀).val - dist c (central (H N)).val at hN
    have hgt : R₀ < dist c (central (H N)).val := hstrict (H N)
    linarith
  have hsummable : Summable loss :=
    summable_of_sum_range_le (fun k => (hloss_pos k).le) hsum_le
  have hloss_zero : Tendsto loss atTop (𝓝 0) := hsummable.tendsto_atTop_zero
  have hdist_le0 : ∀ k : ℕ, dist c (central (H k)).val ≤ dist c (central H₀).val := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hdec k).le.trans ih
  have hgap0 : 0 < dist c (central H₀).val - R₀ := sub_pos.mpr (hstrict H₀)
  have hrad_sq_zero : Tendsto (fun k : ℕ => (Surgery.Edge.radius (H k)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_)
      (by simpa using hloss_zero.const_mul (1024 * (dist c (central H₀).val - R₀)))
    have hgapk : 0 < dist c (central (H k)).val - R₀ := sub_pos.mpr (hstrict (H k))
    have hgap_le : dist c (central (H k)).val - R₀ ≤ dist c (central H₀).val - R₀ := by
      linarith [hdist_le0 k]
    calc (Surgery.Edge.radius (H k)) ^ 2
        = (1024 * (dist c (central (H k)).val - R₀)) * loss k := by
            dsimp [loss]
            field_simp
      _ ≤ (1024 * (dist c (central H₀).val - R₀)) * loss k :=
            mul_le_mul_of_nonneg_right (by linarith) (hloss_pos k).le
  have hrad_zero : Tendsto (fun k : ℕ => Surgery.Edge.radius (H k)) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hrad_sq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k => Real.sqrt_sq (Surgery.Edge.pos (H k)).le
  have hjac_top : Tendsto (fun k : ℕ => jac (H k)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let ε : ℝ := 1 / (4 * max M 1)
    have hε : 0 < ε := by positivity
    filter_upwards [eventually_atTop.2 ((Metric.tendsto_atTop.mp hrad_zero) ε hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (Surgery.Edge.pos (H k))] at hk
    have hsc := (Surgery.Edge.scales (H k)).1
    have hrpos := Surgery.Edge.pos (H k)
    have hM1 : M ≤ max M 1 := le_max_left _ _
    have h1M : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h4 : 4 * Surgery.Edge.radius (H k) < 1 / max M 1 := by
      dsimp [ε] at hk
      have : 4 * (1 / (4 * max M 1)) = 1 / max M 1 := by field_simp
      linarith
    have hjac_gt : max M 1 < jac (H k) := by
      have h1 : 1 ≤ (4 * Surgery.Edge.radius (H k)) * jac (H k) := by linarith
      have h2 : (4 * Surgery.Edge.radius (H k)) * jac (H k) < (1 / max M 1) * jac (H k) :=
        mul_lt_mul_of_pos_right h4 (jac_pos (H k))
      have h3 : 1 < (1 / max M 1) * jac (H k) := lt_of_le_of_lt h1 h2
      rw [one_div_mul_eq_div, lt_div_iff₀ h1M] at h3
      linarith
    linarith
  exact ⟨H, rfl, hHstep, hdec, hsummable, hrad_zero, hjac_top⟩

/-- Original Theorem 2 (All 5 Cells — `Surgery.WideFlat` Fixed-Gain `LocalCubic.Target.Initial` &
`WideFlat.Return` Dichotomy + Weak-Return `Initial` Lock). -/
public theorem not_ample_wideFlat_fixed_gain_initial_and_weak_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c) :
    (∀ {δ A ε α : ℝ} {q : ℕ}, 0 < δ → 0 < A → 0 < q → 0 < ε → 0 < α → α ≤ 1 →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
        LocalCubic.Target.Initial c n q α ∨
        Surgery.WideFlat.Return c (critical n c) (n / q + 1) (α * ‖critical n c‖) ε) ∧
    (∀ {δ A B α : ℝ} {q : ℕ}, 0 < δ → 0 < A → 0 < q → 1 ≤ B → 0 < α →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
        Surgery.WideFlat.Shield c (n / q) ‖critical n c‖ B →
          LocalCubic.Target.Initial c n q α) ∧
    (∀ {B α : ℝ} {q : ℕ}, 0 < q → 1 ≤ B → 0 < α →
      ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, ‖dyn c (n + 1)‖ ≤ η →
        Surgery.WideFlat.Shield c (n / q) ‖critical n c‖ B →
          LocalCubic.Target.Initial c n q α) := by
  refine ⟨fun hδ hA hq hε hα hα1 => Surgery.WideFlat.alternative hinf.exceptional_mem hnotA hδ hA hq hε hα hα1,
    fun hδ hA hq hB hα => Surgery.WideFlat.initial hinf hnotA hδ hA hq hB hα, ?_⟩
  intro B α q hq hB hα
  obtain ⟨η, hη, hw⟩ := Surgery.WideFlat.weak hq hB hα
  exact ⟨η, hη, fun n hdyn hsh => hw hinf hdyn hsh⟩

/-- Original Theorem 3 (All 5 Cells — Universal `Surgery.Horizon` Dichotomy &
`Surgery.Circuit.degree` Blowup). -/
public theorem not_ample_horizon_dichotomy_and_circuit_degree_blowup
    {c : ℂ} (hc : c ∈ exceptional) (hnotA : ¬Ample c) :
    (∀ {C A : ℝ}, 1 ≤ C → 1 ≤ A →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
        A * Surgery.Crowd.times n H < Surgery.Crowd.total c n (dist c (central H).val)
          (Surgery.Circuit.near c n (2 * Surgery.Horizon.radius c C n H)) ∨
        ∃ V : ↑components, dist c (central V).val ≤ 200000001 * Surgery.Horizon.radius c C n H ∧
          A * (period V : ℝ) < period H) ∧
    (∀ {C : ℝ} (m : ℕ), 1 ≤ C →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
        m < Surgery.Circuit.degree c n (Surgery.Circuit.threshold C m n)) ∧
    (∀ {C B : ℝ} (m : ℕ), 1 ≤ C → 1 ≤ B →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
        Cluster.mass n (Surgery.Barrier.roots c n B) ≤ m →
          B ≤ (12 * Surgery.Circuit.scale m n) ^ m * ‖dyn c n‖) :=
  ⟨fun hC hA => Surgery.Horizon.obstruction hc.2 hC hA hnotA,
    fun m hC => Surgery.Circuit.obstruction hc.2 hnotA hC m,
    fun m hC hB => Surgery.Circuit.radial_obstruction hc.2 hnotA hC hB m⟩

/-- Original Theorem 4 (Upgraded Exact 5-Cell Reduction of `volume {c | InfiniteReturns c} = 0`). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_hidden_descent_horizon_circuit_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ {C : ℝ} (m : ℕ), 1 ≤ C → ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          m < Surgery.Circuit.degree c n (Surgery.Circuit.threshold C m n))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∀ {C : ℝ} (m : ℕ), 1 ≤ C → ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          m < Surgery.Circuit.degree c n (Surgery.Circuit.threshold C m n))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∀ {C : ℝ} (m : ℕ), 1 ≤ C → ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          m < Surgery.Circuit.degree c n (Surgery.Circuit.threshold C m n))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
          ∀ H₀ : ↑components, ∃ H : ℕ → ↑components, H 0 = H₀ ∧
            (∀ k : ℕ, dist c (central (H (k + 1))).val < dist c (central (H k)).val) ∧
            Summable (fun k : ℕ =>
              (Surgery.Edge.radius (H k)) ^ 2 / (1024 * (dist c (central (H k)).val - R₀))) ∧
            Tendsto (fun k : ℕ => jac (H k)) atTop atTop)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
          ∀ H₀ : ↑components, ∃ H : ℕ → ↑components, H 0 = H₀ ∧
            (∀ k : ℕ, dist c (central (H (k + 1))).val < dist c (central (H k)).val) ∧
            Summable (fun k : ℕ =>
              (Surgery.Edge.radius (H k)) ^ 2 / (1024 * (dist c (central (H k)).val - R₀))) ∧
            Tendsto (fun k : ℕ => jac (H k)) atTop atTop)} = 0 := by
  have hbase := volume_infiniteReturns_eq_zero_iff_fivefold_parabola_layer_hidden_cells
  constructor
  · intro h0
    refine ⟨measure_mono_null (fun c hc => hc.1) h0,
      measure_mono_null (fun c hc => hc.1) h0,
      measure_mono_null (fun c hc => hc.1) h0,
      measure_mono_null (fun c hc => hc.1) h0,
      measure_mono_null (fun c hc => hc.1) h0⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [hbase]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine measure_mono_null (fun c hc => ?_) h1
      rcases hc with ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, _, _⟩
      exact ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA,
        fun m hC => Surgery.Circuit.obstruction hinf.exceptional_mem.2 hnotA hC m⟩
    · refine measure_mono_null (fun c hc => ?_) h2
      rcases hc with ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, _, _⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA,
        fun m hC => Surgery.Circuit.obstruction hinf.exceptional_mem.2 hnotA hC m⟩
    · refine measure_mono_null (fun c hc => ?_) h3
      rcases hc with ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA, _, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA,
        fun m hC => Surgery.Circuit.obstruction hinf.exceptional_mem.2 hnotA hC m⟩
    · refine measure_mono_null (fun c hc => ?_) h4
      rcases hc with ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, _, _⟩
      obtain ⟨R₀, hR₀, hst, hch⟩ := hidden_iterated_parabola_descent_chain hh
      refine ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, ⟨R₀, hR₀, hst, fun H₀ => ?_⟩⟩
      obtain ⟨H, h0, _, hdec, hsum, _, hjac⟩ := hch H₀
      exact ⟨H, h0, hdec, hsum, hjac⟩
    · refine measure_mono_null (fun c hc => ?_) h5
      rcases hc with ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne, _, _⟩
      obtain ⟨R₀, hR₀, hst, hch⟩ := hidden_iterated_parabola_descent_chain hh
      refine ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne, ⟨R₀, hR₀, hst, fun H₀ => ?_⟩⟩
      obtain ⟨H, h0, _, hdec, hsum, _, hjac⟩ := hch H₀
      exact ⟨H, h0, hdec, hsum, hjac⟩

end
end MandelbrotArea.QuadTransferKoebeHiddenDescentHorizonCircuitBridge
