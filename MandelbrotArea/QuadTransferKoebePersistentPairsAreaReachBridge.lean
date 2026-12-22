module

public import MandelbrotArea.QuadTransferKoebeTwoScalePressureWholeProductBridge
public import MandelbrotArea.RimReturnGapPairs
public import MandelbrotArea.RimReturnGapLocalCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 154: Unconditional `RimReturn.FullPull.PersistentPairs` Collapse, Cell 1 `StrictInterior`
# `Gap.Local.relative` Derivative-Jump Lock, Universal `Cluster.Nearest` Area/Reach Vanishing,
# and `Periods.hidden` Un-Attenuated `Surgery.Pressure` Blowup

1. **Unconditional `RimReturn.FullPull.PersistentPairs` Collapse (All 5 Open Cells):**
   Applies `RimReturnGapSupply.not_missing` and `RimReturnGapPairs.pairs` / `uniform_pairs` to
   collapse Pass 153's `PersistentPairs c ∨ Missing c` unconditionally to
   `¬Missing c ∧ PersistentPairs c` with universal (parameter-independent) constants `A > 0, B ≥ 1`.

2. **Cell 1 `StrictInteriorMacroscopicWindowPeer` Confrontation with `Gap.Local.relative`:**
   Along any strict-interior witnessing sequence `(ε, U, r)` (where `ε ≤ Contacts.gain c (period (U k) - 1)`
   holds at every active scale), `RimReturnGapLocalCoverage.Gap.Local.relative` forces for every
   `A ≥ 1` and `R > 0` a threshold `δ > 0` such that any active scale with `‖dyn c (period (U k))‖ ≤ δ`
   admits an earlier iterate `i < period (U k)` with BOTH `A * ‖dyn c i‖ < ‖dyn c (period (U k))‖`
   AND `dist (critical i c) (critical (period (U k)) c) ≤ R * ‖critical (period (U k) - 1) c‖^2`.

3. **Universal `Cluster.Nearest` Area, `times * Edge.radius`, and `Parabola.reach` Vanishing
   (Unconditional — NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):**
   Using `component_sum : ∑' U : ↑components, volume U.val = volume attracting` and
   `Cluster.no_fixed`, proves `Tendsto H atTop cofinite` for every sequence `H : ℕ → ↑components`
   eventually satisfying `Cluster.Nearest c n (H n)`, hence:
   `period (H n) → ∞`, `volume.real (H n).val → 0`, `times n (H n) * Edge.radius (H n) → 0`,
   `Parabola.reach n (H n) → 0`, `Edge.radius (H n) → 0`, and `jac (H n) → ∞`.

4. **`Periods.hidden` Descent-Chain Area Summability & Un-Attenuated `Surgery.Pressure` Blowup
   (Cells 4 & 5):**
   - Proves `Summable (fun k => volume.real (H k).val)` along Pass 153's injective descent chain
     on `c ∈ Periods.hidden` (NO `¬Ample`, NO `Visits.Low`).
   - Combines `Parabola.reach n (H n) → 0` with `R₀ < dist c (central (H n)).val` to prove
     eventually `2 * reach n (H n) ≤ dist c (central (H n)).val`, cancelling `reach n (H n) > 0`
     from Pass 153's `Surgery.Pressure` lock and yielding un-attenuated blowup (NO `Visits.Low`)
     at every `n` with `10^34 ≤ times n (H n)`:
     `B * (Pressure.strength c n (H n) (2 * d) (reach n (H n)) + times n (H n)) < 8 * burden c n 1 (2 * d)`
     and `B * Strip.weight (central (H n)).val (complete n (H n)) (reach n (H n)) < 8 * burden c n 1 (2 * d)`.

5. **Upgraded Exact 5-Cell Reduction:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_twoscale_pressure_wholeproduct_cells` to
   `volume_infiniteReturns_eq_zero_iff_fivefold_persistentPairs_area_reach_cells`.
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
open MandelbrotArea.QuadTransferKoebeHiddenDescentHorizonCircuitBridge
open MandelbrotArea.QuadTransferKoebeTwoScalePressureWholeProductBridge

namespace MandelbrotArea.QuadTransferKoebePersistentPairsAreaReachBridge
noncomputable section

private lemma summable_component_volume_real :
    Summable (fun U : ↑components => volume.real U.val) := by
  have hfin : volume attracting ≠ ⊤ :=
    measure_ne_top_of_subset all_subset Interior.finite_M
  have htsum : ∑' U : ↑components, volume U.val ≠ ⊤ := by
    rw [component_sum]
    exact hfin
  simpa [measureReal_def] using ENNReal.summable_toReal htsum

/-- Original Theorem 1 (Unconditional `RimReturn.FullPull.PersistentPairs` Collapse — All 5 Cells):
Collapses Pass 153's `PersistentPairs c ∨ Missing c` unconditionally to
`¬Missing c ∧ PersistentPairs c` on every `c` with `InfiniteReturns c ∧ ¬Ample c`, and packages
the universal (parameter-independent) `Gap.uniform_pairs` constants `A > 0, B ≥ 1`. -/
public theorem infiniteReturns_not_ample_uniform_persistentPairs_collapse :
    (∀ {c : ℂ}, Renorm.InfiniteReturns c → ¬Ample c →
      ¬Ramified.Landing.FullPull.Missing c ∧ Ramified.Landing.FullPull.PersistentPairs c) ∧
    (∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
      ∀ c : ℂ, Renorm.InfiniteReturns c → ¬Ample c →
        ∀ (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
          ∃ n z, 0 < n ∧ ‖z‖ < δ ∧ Slow c z n A B ∧ Both c z n N ε) :=
  ⟨fun hinf hnotA => ⟨Gap.not_missing hinf, Gap.pairs hinf hnotA⟩, Gap.uniform_pairs⟩

/-- Original Theorem 2 (Cell 1 `StrictInteriorMacroscopicWindowPeer` Confrontation with
`RimReturnGapLocalCoverage.Gap.Local.relative`):
Along any witnessing strict-interior sequence `(ε, U, r)` (where `ε ≤ Contacts.gain c (period (U k) - 1)`
holds at every active scale), for every `A ≥ 1` and `R > 0` there exists `δ > 0` such that
eventually for every active strict-interior scale `k`, any ceiling `‖dyn c (period (U k))‖ ≤ δ`
forces an earlier iterate `i < period (U k)` with BOTH `A * ‖dyn c i‖ < ‖dyn c (period (U k))‖`
AND `dist (critical i c) (critical (period (U k)) c) ≤ R * ‖critical (period (U k) - 1) c‖ ^ 2`. -/
public theorem strictInterior_gap_local_relative_derivative_jump_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
      0 < ε ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k) ∧
      ∀ {A R : ℝ}, 1 ≤ A → 0 < R →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            ‖dyn c (period (U k))‖ ≤ δ →
            ∃ i < period (U k),
              A * ‖dyn c i‖ < ‖dyn c (period (U k))‖ ∧
              dist (critical i c) (critical (period (U k)) c) ≤
                R * ‖critical (period (U k) - 1) c‖ ^ 2 := by
  have hexc : c ∈ exceptional := hinf.exceptional_mem
  have hna : c ∉ attracting := hexc.2
  rcases hsi with ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩
  have hgain_ev : ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
      2 ≤ period (U k) ∧ ε ≤ Contacts.gain c (period (U k) - 1) := by
    filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2)] with k hwk hpk hrk hdist
    refine ⟨hpk, ?_⟩
    have hclear : Schottky.clear c (4 * r k) (period (U k) - 1) := by
      intro t ht i hi
      have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
        rw [Metric.mem_ball] at ht ⊢
        have htri := dist_triangle t c (central (U k)).val
        have hlt1 : 4 / (1 + ε) < 4 := by
          rw [div_lt_iff₀ (by linarith : 0 < 1 + ε)]
          linarith
        have h4lt : dist c (central (U k)).val < 4 * r k :=
          hdist.trans_lt (mul_lt_mul_of_pos_right hlt1 hrk)
        linarith
      exact hwk.free t ht_in i hi
    have hprox_prev : 4 * r k ≤ Contacts.proximity c (period (U k) - 2) := by
      by_contra hlt
      push Not at hlt
      have hspec := (Contacts.closest_spec c (period (U k) - 2)).1
      have hG_per : period (Contacts.closest c (period (U k) - 2)) ≤ period (U k) - 1 := by omega
      have hG_in : (central (Contacts.closest c (period (U k) - 2))).val ∈ ball c (4 * r k) := by
        rw [Metric.mem_ball, dist_comm]
        exact hlt
      have hG_pos : 0 < period (Contacts.closest c (period (U k) - 2)) := period_pos _
      exact hclear (central (Contacts.closest c (period (U k) - 2))).val hG_in
        (period (Contacts.closest c (period (U k) - 2)) - 1) (by omega) (central_hit _).hit
    have hprox_cur : Contacts.proximity c (period (U k) - 1) ≤ dist c (central (U k)).val := by
      have hle := (Contacts.closest_spec c (period (U k) - 1)).2 (U k) (by omega)
      simpa [Contacts.proximity, dist_comm] using hle
    have hprox_pos : 0 < Contacts.proximity c (period (U k) - 1) :=
      Contacts.proximity_pos hna (period (U k) - 1)
    unfold Contacts.gain
    have hsub : period (U k) - 1 - 1 = period (U k) - 2 := by omega
    rw [hsub]
    have hpos1 : 0 < 1 + ε := by linarith
    have hmul : (1 + ε) * dist c (central (U k)).val ≤ 4 * r k := by
      have h1 := mul_le_mul_of_nonneg_left hdist hpos1.le
      have h2 : (1 + ε) * (4 / (1 + ε) * r k) = 4 * r k := by field_simp [hpos1.ne']
      linarith
    have h1 : (1 + ε) * Contacts.proximity c (period (U k) - 1) ≤
        Contacts.proximity c (period (U k) - 2) := by
      nlinarith
    have h2 : 1 + ε ≤ Contacts.proximity c (period (U k) - 2) /
        Contacts.proximity c (period (U k) - 1) :=
      (le_div_iff₀ hprox_pos).mpr h1
    linarith
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hper ⊢
    intro N
    obtain ⟨K, hK⟩ := hper (N + 1)
    exact ⟨K, fun k hk => by have := hK k hk; omega⟩
  refine ⟨ε, U, r, hε, hr0, hper, hfreq, fun {A R} hA hR => ?_⟩
  obtain ⟨δ, hδ, hrel⟩ := Gap.Local.relative hexc hnotA hA hε hR
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hgain_ev, hper_sub.eventually hrel] with k hgk hrelk hrk hdist hdyn
  obtain ⟨hpk, hgain⟩ := hgk hrk hdist
  have hsub1 : period (U k) - 1 + 1 = period (U k) := by omega
  rw [hsub1] at hrelk
  exact hrelk hdyn hgain

/-- Original Theorem 3 (Universal `Cluster.Nearest` Area, `times * Edge.radius`, and
`Parabola.reach` Vanishing — Unconditional, NO `¬Ample`, NO `Visits.Low`):
For EVERY `c ∉ attracting` and EVERY sequence `H : ℕ → ↑components` eventually satisfying
`Cluster.Nearest c n (H n)`:
- `Tendsto H atTop cofinite` and `Tendsto (fun n => period (H n)) atTop atTop`;
- `Tendsto (fun n => volume.real (H n).val) atTop (𝓝 0)`;
- `Tendsto (fun n => Surgery.Crowd.times n (H n) * Surgery.Edge.radius (H n)) atTop (𝓝 0)`;
- `Tendsto (fun n => Surgery.Parabola.reach n (H n)) atTop (𝓝 0)`;
- `Tendsto (fun n => Surgery.Edge.radius (H n)) atTop (𝓝 0)` and `Tendsto (fun n => jac (H n)) atTop atTop`. -/
public theorem not_attracting_nearest_area_reach_vanishing
    {c : ℂ} (hc : c ∉ attracting) {H : ℕ → ↑components}
    (hnear : ∀ᶠ n : ℕ in atTop, Cluster.Nearest c n (H n)) :
    Tendsto H atTop cofinite ∧
    Tendsto (fun n : ℕ => period (H n)) atTop atTop ∧
    Tendsto (fun n : ℕ => volume.real (H n).val) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Surgery.Crowd.times n (H n) * Surgery.Edge.radius (H n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Surgery.Parabola.reach n (H n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Surgery.Edge.radius (H n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => jac (H n)) atTop atTop := by
  have hcof : Tendsto H atTop cofinite := by
    rw [Filter.tendsto_def]
    intro s hs
    have hfin : sᶜ.Finite := Filter.mem_cofinite.mp hs
    have hall : ∀ᶠ n : ℕ in atTop, ∀ G ∈ hfin.toFinset, H n ≠ G := by
      rw [Filter.eventually_all_finset]
      intro G _
      filter_upwards [hnear, Cluster.no_fixed hc G] with n hn hnf hEq
      exact hnf (hEq ▸ hn)
    filter_upwards [hall] with n hn
    by_contra hns
    exact hn (H n) (hfin.mem_toFinset.mpr hns) rfl
  have hper_top : Tendsto (fun n : ℕ => period (H n)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    have hnot : ∀ᶠ n : ℕ in atTop, H n ∉ (Cluster.cutoff N : Set ↑components) := by
      have hs : ((Cluster.cutoff N : Set ↑components)ᶜ) ∈ cofinite := by
        rw [Filter.mem_cofinite, compl_compl]
        exact (Cluster.cutoff N).finite_toSet
      exact hcof.eventually hs
    rcases Filter.eventually_atTop.mp hnot with ⟨M, hM⟩
    refine ⟨M, fun n hn => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : H n ∈ (Cluster.cutoff N : Set ↑components) := by
      simpa [Finset.mem_coe, Cluster.mem_cutoff] using hlt.le
    exact hM n hn hmem
  have hvol0 : Tendsto (fun n : ℕ => volume.real (H n).val) atTop (𝓝 0) :=
    summable_component_volume_real.tendsto_cofinite_zero.comp hcof
  have hprod0 :
      Tendsto (fun n : ℕ => Surgery.Crowd.times n (H n) * Surgery.Edge.radius (H n))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε ^ 2 * Real.pi / (2 * 10 ^ 40) := by positivity
    have hev := (Metric.tendsto_atTop.mp hvol0) _ hε'
    rcases Filter.eventually_atTop.mp (hnear.and (Filter.eventually_atTop.mpr hev)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hHn, hv⟩ := hN n hn
    have hnn : 0 ≤ Surgery.Crowd.times n (H n) * Surgery.Edge.radius (H n) :=
      mul_nonneg (Surgery.Crowd.times_nonneg n (H n)) (Surgery.Edge.pos (H n)).le
    have harea := Surgery.Parabola.nearest_area hc hHn
    have hvol_lt : volume.real (H n).val < ε ^ 2 * Real.pi / (2 * 10 ^ 40) := by
      have hv' : |volume.real (H n).val| < ε ^ 2 * Real.pi / (2 * 10 ^ 40) := by
        simpa [Real.dist_eq] using hv
      exact (le_abs_self _).trans_lt hv'
    have hsq : (Surgery.Crowd.times n (H n) * Surgery.Edge.radius (H n)) ^ 2 < ε ^ 2 := by
      have h1 : (Surgery.Crowd.times n (H n) * Surgery.Edge.radius (H n)) ^ 2 * Real.pi <
          ε ^ 2 * Real.pi := by
        have h2 : 2 * 10 ^ 40 * volume.real (H n).val < ε ^ 2 * Real.pi := by
          have := mul_lt_mul_of_pos_left hvol_lt (by norm_num : (0 : ℝ) < 2 * 10 ^ 40)
          field_simp at this
          linarith
        exact harea.trans_lt h2
      exact lt_of_mul_lt_mul_right h1 Real.pi_pos.le
    have hlt : Surgery.Crowd.times n (H n) * Surgery.Edge.radius (H n) < ε := by
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hlt
  have hreach0 : Tendsto (fun n : ℕ => Surgery.Parabola.reach n (H n)) atTop (𝓝 0) := by
    have hscaled : Tendsto
        (fun n : ℕ => (Surgery.Crowd.times n (H n) * Surgery.Edge.radius (H n)) / (10 : ℝ) ^ 20)
        atTop (𝓝 (0 / (10 : ℝ) ^ 20)) := hprod0.div_const _
    simpa [Surgery.Parabola.reach, zero_div] using hscaled
  have hrad0 : Tendsto (fun n : ℕ => Surgery.Edge.radius (H n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hprod0
    filter_upwards [hnear] with n hn
    have hrad_pos := Surgery.Edge.pos (H n)
    have htimes1 : 1 ≤ Surgery.Crowd.times n (H n) := Surgery.Crowd.times_one hn.1
    rw [Real.norm_eq_abs, abs_of_pos hrad_pos]
    nlinarith
  have hjac_top : Tendsto (fun n : ℕ => jac (H n)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    let ε : ℝ := 1 / (4 * max B 1)
    have hε : 0 < ε := by positivity
    rcases (Metric.tendsto_atTop.mp hrad0) ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hrad_pos := Surgery.Edge.pos (H n)
    have hlt : Surgery.Edge.radius (H n) < ε := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos hrad_pos] at h1
      exact h1
    have hsc := (Surgery.Edge.scales (H n)).1
    have hB1 : B ≤ max B 1 := le_max_left _ _
    have hmax_pos : (0 : ℝ) < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hmul : 1 / 4 < (1 / (4 * max B 1)) * jac (H n) := by
      calc (1 : ℝ) / 4 ≤ Surgery.Edge.radius (H n) * jac (H n) := hsc
        _ < ε * jac (H n) := mul_lt_mul_of_pos_right hlt (jac_pos (H n))
    have hjac_gt : max B 1 < jac (H n) := by
      have h1 : 1 / 4 * (4 * max B 1) < (1 / (4 * max B 1)) * jac (H n) * (4 * max B 1) :=
        mul_lt_mul_of_pos_right hmul (by positivity)
      have hL : 1 / 4 * (4 * max B 1) = max B 1 := by ring
      have hR : (1 / (4 * max B 1)) * jac (H n) * (4 * max B 1) = jac (H n) := by
        field_simp [hmax_pos.ne']
      linarith
    exact hB1.trans hjac_gt.le
  exact ⟨hcof, hper_top, hvol0, hprod0, hreach0, hrad0, hjac_top⟩

/-- Original Theorem 4 (`Periods.hidden` Descent-Chain Area Summability & Un-Attenuated
`Surgery.Pressure` Blowup — Cells 4 & 5):
1. (NO `¬Ample`, NO `Visits.Low`) On every `c ∈ Periods.hidden`, Pass 153's injective
   divergent-period `Parabola.Step` descent chain `H : ℕ → ↑components` satisfies
   `Summable (fun k => volume.real (H k).val)` and `Tendsto (fun k => volume.real (H k).val) atTop (𝓝 0)`.
2. (NO `Visits.Low`) On every `c ∈ Periods.hidden` with `¬Ample c`, every `B ≥ 1`, and every
   sequence `H : ℕ → ↑components` eventually satisfying `Cluster.Nearest c n (H n)`,
   `reach n (H n) → 0` while `R₀ < dist c (central (H n)).val`, so `min (reach n (H n)) (d / 2) = reach n (H n)`
   eventually, cancelling `reach n (H n)` from Pass 153's `Surgery.Pressure` inequalities and giving
   un-attenuated blowup whenever `10^34 ≤ times n (H n)`. -/
public theorem hidden_nearest_unattenuated_pressure_and_descent_area_summability :
    (∀ {c : ℂ}, c ∈ Periods.hidden →
      ∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
        ∀ H₀ : ↑components, ∃ H : ℕ → ↑components,
          H 0 = H₀ ∧
          Function.Injective H ∧
          Tendsto (fun k : ℕ => period (H k)) atTop atTop ∧
          Tendsto (fun k : ℕ => jac (H k)) atTop atTop ∧
          Summable (fun k : ℕ => volume.real (H k).val) ∧
          Tendsto (fun k : ℕ => volume.real (H k).val) atTop (𝓝 0)) ∧
    (∀ {c : ℂ}, c ∈ Periods.hidden → ¬Ample c → ∀ {B : ℝ}, 1 ≤ B →
      ∀ {H : ℕ → ↑components}, (∀ᶠ n : ℕ in atTop, Cluster.Nearest c n (H n)) →
        ∀ᶠ n : ℕ in atTop, (10 : ℝ) ^ 34 ≤ Surgery.Crowd.times n (H n) →
          let d := dist c (central (H n)).val
          2 * Surgery.Parabola.reach n (H n) ≤ d ∧
          B * (Surgery.Pressure.strength c n (H n) (2 * d) (Surgery.Parabola.reach n (H n)) +
              Surgery.Crowd.times n (H n)) <
            8 * Surgery.Prefix.burden c n 1 (2 * d) ∧
          B * Surgery.Strip.weight (central (H n)).val
              (Surgery.Prefix.complete n (H n)) (Surgery.Parabola.reach n (H n)) <
            8 * Surgery.Prefix.burden c n 1 (2 * d)) := by
  constructor
  · intro c hh
    obtain ⟨R₀, hR₀, hdist_gt, hchain⟩ :=
      hidden_descent_chain_injective_period_tendsto_and_rimReturn_dichotomy.1 hh
    refine ⟨R₀, hR₀, hdist_gt, fun H₀ => ?_⟩
    obtain ⟨H, h0, hInj, _, _, hper, _, _, hjac⟩ := hchain H₀
    have hsum_vol : Summable (fun k : ℕ => volume.real (H k).val) :=
      summable_component_volume_real.comp_injective hInj
    exact ⟨H, h0, hInj, hper, hjac, hsum_vol, hsum_vol.tendsto_atTop_zero⟩
  · intro c hh hnotA B hB H hnear
    have hna : c ∉ attracting := by
      rw [Periods.hidden_eq] at hh
      exact (interior_subset hh).2
    obtain ⟨R₀, hR₀, hdist_gt, _⟩ :=
      hidden_descent_chain_injective_period_tendsto_and_rimReturn_dichotomy.1 hh
    have hreach0 : Tendsto (fun n : ℕ => Surgery.Parabola.reach n (H n)) atTop (𝓝 0) :=
      (not_attracting_nearest_area_reach_vanishing hna hnear).2.2.2.2.1
    have hreach_small : ∀ᶠ n : ℕ in atTop, Surgery.Parabola.reach n (H n) ≤ R₀ / 2 := by
      have hev := (Metric.tendsto_atTop.mp hreach0) (R₀ / 2) (by linarith)
      filter_upwards [Filter.eventually_atTop.mpr hev, hnear] with n hn hHn
      have hpos := (Surgery.Parabola.chosen hHn.1).1
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hn
      exact hn.le
    filter_upwards [hnear, hreach_small,
      not_ample_noLow_rayProduct_and_automatic_pressure_blowup hna hnotA hB]
      with n hHn hsmall hpres htimes
    dsimp only
    set d := dist c (central (H n)).val
    have hd_gt : R₀ < d := hdist_gt (H n)
    have h2r : 2 * Surgery.Parabola.reach n (H n) ≤ d := by linarith
    have hmin_eq : min (Surgery.Parabola.reach n (H n)) (d / 2) = Surgery.Parabola.reach n (H n) :=
      min_eq_left (by linarith)
    have hr_pos : 0 < Surgery.Parabola.reach n (H n) := (Surgery.Parabola.chosen hHn.1).1
    obtain ⟨_, _, _, hP1, hP2⟩ := hpres (H n) hHn htimes
    rw [hmin_eq] at hP1 hP2
    have hP1' : Surgery.Parabola.reach n (H n) *
        (B * (Surgery.Pressure.strength c n (H n) (2 * d) (Surgery.Parabola.reach n (H n)) +
          Surgery.Crowd.times n (H n))) <
        Surgery.Parabola.reach n (H n) * (8 * Surgery.Prefix.burden c n 1 (2 * d)) := by
      linarith
    have hP2' : Surgery.Parabola.reach n (H n) *
        (B * Surgery.Strip.weight (central (H n)).val
          (Surgery.Prefix.complete n (H n)) (Surgery.Parabola.reach n (H n))) <
        Surgery.Parabola.reach n (H n) * (8 * Surgery.Prefix.burden c n 1 (2 * d)) := by
      linarith
    exact ⟨h2r, lt_of_mul_lt_mul_left hP1' hr_pos.le, lt_of_mul_lt_mul_left hP2' hr_pos.le⟩

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction of `volume {c | InfiniteReturns c} = 0`):
Collapses `PersistentPairs c ∨ Missing c` to unconditional `Ramified.Landing.FullPull.PersistentPairs c`
on all 5 open cells, adds the unconditional `Cluster.Nearest` vanishing lock across all 5 cells,
and adds `Summable (fun k => volume.real (H k).val)` on Cells 4–5 (`Periods.hidden`). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_persistentPairs_area_reach_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∀ H : ℕ → ↑components, (∀ᶠ n : ℕ in atTop, Cluster.Nearest c n (H n)) →
          Tendsto (fun n : ℕ => Surgery.Parabola.reach n (H n)) atTop (𝓝 0))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∀ H : ℕ → ↑components, (∀ᶠ n : ℕ in atTop, Cluster.Nearest c n (H n)) →
          Tendsto (fun n : ℕ => Surgery.Parabola.reach n (H n)) atTop (𝓝 0))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∀ H : ℕ → ↑components, (∀ᶠ n : ℕ in atTop, Cluster.Nearest c n (H n)) →
          Tendsto (fun n : ℕ => Surgery.Parabola.reach n (H n)) atTop (𝓝 0))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
          ∀ H₀ : ↑components, ∃ H : ℕ → ↑components, H 0 = H₀ ∧ Function.Injective H ∧
            Tendsto (fun k : ℕ => period (H k)) atTop atTop ∧
            Tendsto (fun k : ℕ => jac (H k)) atTop atTop ∧
            Summable (fun k : ℕ => volume.real (H k).val))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ < dist c (central H).val) ∧
          ∀ H₀ : ↑components, ∃ H : ℕ → ↑components, H 0 = H₀ ∧ Function.Injective H ∧
            Tendsto (fun k : ℕ => period (H k)) atTop atTop ∧
            Tendsto (fun k : ℕ => jac (H k)) atTop atTop ∧
            Summable (fun k : ℕ => volume.real (H k).val))} = 0 := by
  have hbase := volume_infiniteReturns_eq_zero_iff_fivefold_twoscale_pressure_wholeproduct_cells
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
        Gap.pairs hinf hnotA,
        fun H hnear => (not_attracting_nearest_area_reach_vanishing hinf.exceptional_mem.2 hnear).2.2.2.2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h2
      rcases hc with ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, _, _⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA,
        Gap.pairs hinf hnotA,
        fun H hnear => (not_attracting_nearest_area_reach_vanishing hinf.exceptional_mem.2 hnear).2.2.2.2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h3
      rcases hc with ⟨hinf, hrem, huc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA, _, _⟩
      exact ⟨hinf, hrem, huc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA,
        Gap.pairs hinf hnotA,
        fun H hnear => (not_attracting_nearest_area_reach_vanishing hinf.exceptional_mem.2 hnear).2.2.2.2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h4
      rcases hc with ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnnr, hnexp, _, _⟩
      obtain ⟨R₀, hR₀, hdist_gt, hchain⟩ :=
        hidden_nearest_unattenuated_pressure_and_descent_area_summability.1 hhid
      exact ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnnr, hnexp,
        Gap.pairs hinf hnotA,
        ⟨R₀, hR₀, hdist_gt, fun H₀ => by
          obtain ⟨H, h0, hInj, hper, hjac, hsum, _⟩ := hchain H₀
          exact ⟨H, h0, hInj, hper, hjac, hsum⟩⟩⟩
    · refine measure_mono_null (fun c hc => ?_) h5
      rcases hc with ⟨hinf, hhid, huc, hmse, hzd, hnotA, hsub, hnnr, hnexp, _, _⟩
      obtain ⟨R₀, hR₀, hdist_gt, hchain⟩ :=
        hidden_nearest_unattenuated_pressure_and_descent_area_summability.1 hhid
      exact ⟨hinf, hhid, huc, hmse, hzd, hnotA, hsub, hnnr, hnexp,
        Gap.pairs hinf hnotA,
        ⟨R₀, hR₀, hdist_gt, fun H₀ => by
          obtain ⟨H, h0, hInj, hper, hjac, hsum, _⟩ := hchain H₀
          exact ⟨H, h0, hInj, hper, hjac, hsum⟩⟩⟩

end
end MandelbrotArea.QuadTransferKoebePersistentPairsAreaReachBridge
