module

public import MandelbrotArea.QuadTransferKoebeTimeGapExpandableAvoidBridge
public import MandelbrotArea.RescaleMatchedAvoid
public import MandelbrotArea.RimReturnGapCoupledAvoid
public import MandelbrotArea.SurgeryEarlySplitPair
public import MandelbrotArea.SurgeryEarlySplitGap
public import MandelbrotArea.RimReturnGapPowerTerminal

/-!
# Pass 159: Matched-Guided Coupled Avoidance, Early-Split Local Sweep Pairs, and Shielded Backward-Inverse Cubic Floors

Building directly on Pass 158 (`QuadTransferKoebeTimeGapExpandableAvoidBridge.lean`), this module
exploits five previously unused prebuilt non-`Missing`, non-`NoTwelve` complex-plane modules
(`RescaleMatchedAvoid`, `RimReturnGapCoupledAvoid`, `SurgeryEarlySplitPair`, `SurgeryEarlySplitGap`,
and `RimReturnGapPowerTerminal`) against our 5 open cells:

1. **Original Theorem 1 (`infiniteReturns_not_ample_matched_guided_simultaneous_avoid_and_coupled_apart`):**
   Fuses `RescaleMatchedAvoid.avoided_samples`, `RimReturnGapCoupledAvoid.away`, and Pass 157's
   `TubeQuiet` (`Contacts.gain c i → 0`) onto the exact same infinitely many matched-guided
   branches `(i, m, b, Z)` on every `InfiniteReturns c ∧ ¬Ample c` parameter (all 5 open cells):
   simultaneously `‖critical i c‖ < r`, `Contacts.gain c i < γ`, `Gap.Guided c m i b η`,
   `Pull c (Contacts.proximity c i) i Z`, `Gap.Matched c (Z c) i b η`, full-depth
   avoidance `Z a ≠ critical (i + 1) a` on `(1 + δ) * dist a c ≤ Contacts.proximity c i`, AND
   `Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z` for every earlier `j < i`
   with `‖critical j c‖ ≤ T * b` and `ε ≤ ‖dyn c (j + 1)‖`.

2. **Original Theorem 2 (`infiniteReturns_not_ample_earlySplit_pair_and_core_hole`):**
   Fuses `SurgeryEarlySplitPair.pair`, `SurgeryEarlySplitGap.core`, and `SurgeryEarlySplitGap.hole`
   on all 5 open cells: at every sufficiently late bounded-derivative, high-gain, prefix-shielded
   return (`‖dyn c (n + 1)‖ ≤ A`, `δ ≤ Contacts.gain c n`, `n + 1 ≤ q * (m + 1)`,
   `WideFlat.Shield c m ‖critical n c‖ B`), forces simultaneously an `EarlySplit.Pair c n i j k T η ε`
   (with `2 * i < n`, `‖dyn c (i + 1)‖ ≤ ε * ‖dyn c (n + 1)‖`, and `Sweep.Branches.Local`),
   an `Gap.RigidReturn.Extension.Base` anchor `k ≤ m`, and uniform circular-shell avoidance around every
   `‖x‖ = ‖critical n c‖`.

3. **Original Theorem 3 (`strictInterior_earlySplit_pair_lock`):**
   Specializes `SurgeryEarlySplitPair.pair` onto Cell 1's active strict-interior scales `(ε₀, U, r)`
   where `ε₀ ≤ Contacts.gain c (period (U k) - 1)` holds unconditionally: any bounded-derivative
   active scale retaining a prefix `WideFlat.Shield` at `m` with `period (U k) ≤ q * (m + 1)`
   produces an arbitrarily weak strictly earlier return `2 * i < period (U k) - 1` carrying a
   `Sweep.Branches.Local` branch.

4. **Original Theorem 4 (`infiniteReturns_shielded_backward_inverse_cubic_floor`):**
   Unconditional cubic derivative floor from `RimReturnGapPowerTerminal.terminal` (NO `¬Ample`,
   NO `Low`) for every `InfiniteReturns c` parameter at any `Gap.Shielded c k B` return and any
   earlier comparable-scale return `n ≤ k` carrying a `Backward.Inverse` disk of radius
   `≥ ε * ‖critical k c‖`.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_matched_avoid_early_split_cells`):**
   Upgrades Pass 158's exact 5-cell equivalence by attaching the simultaneous `RescaleMatchedAvoid`
   + `Coupled.Apart` + `TubeQuiet` matched-guided branch lock to all 5 open cells.
-/

namespace MandelbrotArea.QuadTransferKoebeMatchedAvoidEarlySplitBridge

noncomputable section

open scoped Topology Real ENNReal
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Expansion
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.Visits.Rescaling
open MandelbrotArea.Periods.Surgery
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
open MandelbrotArea.QuadTransferKoebePersistentPairsAreaReachBridge
open MandelbrotArea.QuadTransferKoebeSynchronizedSupplySignCrossBridge
open MandelbrotArea.QuadTransferKoebeSweepStrongRotorRigidBridge
open MandelbrotArea.QuadTransferKoebeVisitSingleTubeQuietBridge
open MandelbrotArea.QuadTransferKoebeTimeGapExpandableAvoidBridge

/-- Helper: `Schottky.clear c (Contacts.proximity c n) n` holds for every `c : ℂ` and `n : ℕ`. -/
private lemma clear_proximity (c : ℂ) (n : ℕ) :
    Schottky.clear c (Contacts.proximity c n) n := by
  intro x hx i hi hcrit
  obtain ⟨H, hH, hdvd⟩ := Visits.LocalSize.hit hcrit
  have hper : period H ≤ n + 1 := (Nat.le_of_dvd (Nat.succ_pos i) hdvd).trans (by omega)
  have hle : Contacts.proximity c n ≤ dist c (central H).val :=
    (Contacts.closest_spec c n).2 H hper
  rw [hH] at hle
  have hlt : dist c x < Contacts.proximity c n := by
    rw [Metric.mem_ball, dist_comm] at hx
    exact hx
  linarith

/-- Original Theorem 1 (Simultaneous Matched-Guided Avoidance, Coupled-Branch Separation, and
`TubeQuiet` Gain Vanishing — All 5 Open Cells):
There exists a universal `η ∈ (0, 1)` such that on every `InfiniteReturns c ∧ ¬Ample c`, for every
`δ > 0`, `r > 0`, `γ > 0`, `T ≥ 1`, and `ε > 0`, infinitely often in `i` there is a matched-guided
pullback branch `(m, b, Z)` over `ball c (Contacts.proximity c i)` satisfying simultaneously:
1. `‖critical i c‖ < r` and `Contacts.gain c i < γ`;
2. `Gap.Guided c m i b η`, `Pull c (Contacts.proximity c i) i Z`, `Gap.Matched c (Z c) i b η`;
3. Full-depth avoidance: `∀ a, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a`;
4. Coupled-branch separation at every earlier bounded-scale, lower-bounded-derivative return `j < i`:
   `Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z`. -/
public theorem infiniteReturns_not_ample_matched_guided_simultaneous_avoid_and_coupled_apart :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ {c : ℂ}, Renorm.InfiniteReturns c → ¬Ample c →
        ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
          ∃ᶠ i : ℕ in atTop,
            ‖critical i c‖ < r ∧
            Contacts.gain c i < γ ∧
            ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
              Gap.Guided c m i b η ∧
              Pull c (Contacts.proximity c i) i Z ∧
              Gap.Matched c (Z c) i b η ∧
              (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
              (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z) := by
  obtain ⟨η, hη0, hη1, havoid⟩ := Rescaling.Span.avoided_samples
  refine ⟨η, hη0, hη1, ?_⟩
  intro c hinf hnotA δ r γ T ε hδ hr hγ hT hε
  have hfreq := havoid c hinf hnotA δ r hδ hr
  have hquiet := (not_ample_shielded_and_guided_contacts_gain_vanishing hinf.exceptional_mem hnotA).2
    hη0 hη1 hγ
  have haway := Gap.Coupled.away hinf.exceptional_mem.2 hnotA hδ hT hη0 hη1 hε
  have hcomb := hfreq.and_eventually (hquiet.and haway)
  refine hcomb.mono ?_
  rintro i ⟨⟨hcrit, m, b, Z, hguided, hpull, hmatched, hne⟩, ⟨hq, haw⟩⟩
  have hgain : Contacts.gain c i < γ := hq ⟨m, b, hguided⟩
  refine ⟨hcrit, hgain, m, b, Z, hguided, hpull, hmatched, hne, ?_⟩
  intro j hji hscale hdyn
  have hprox_pos : 0 < Contacts.proximity c i := Contacts.proximity_pos hinf.exceptional_mem.2 i
  have h1d_pos : 0 < 1 + δ := by linarith
  have hr_pos : 0 < Contacts.proximity c i / (1 + δ) := div_pos hprox_pos h1d_pos
  have hmul : (1 + δ) * (Contacts.proximity c i / (1 + δ)) ≤ Contacts.proximity c i := by
    rw [mul_div_cancel₀ _ h1d_pos.ne']
  exact haw hguided (clear_proximity c i) hr_pos hmul hpull hmatched hji hscale hdyn

/-- Original Theorem 2 (Universal Early-Split Local Sweep Pair, Extension Base, and Circular-Shell
Avoidance — All 5 Open Cells):
For every `B ≥ 1`, `ε > 0`, and `δ₀ ∈ (0, 1/4]`, there exist universal constants `T ≥ 1`, `η > 0`,
`σ ∈ (0, 3]`, and `η_h > 0` such that on every `InfiniteReturns c ∧ ¬Ample c` and for every
`A > 0`, `δ > 0`, `q > 0`, eventually at every return `n` with `‖dyn c (n + 1)‖ ≤ A`,
`δ ≤ Contacts.gain c n`, `n + 1 ≤ q * (m + 1)`, and `WideFlat.Shield c m ‖critical n c‖ B`:
1. `∃ i, ∃ j < m, ∃ k, Surgery.EarlySplit.Pair c n i j k T η ε`;
2. `∃ k ≤ m, Gap.RigidReturn.Extension.Base c k (σ * ‖critical n c‖) ∧ ∀ j < m, ‖critical j c‖ ≤ 3 * ‖critical n c‖ → j < k`;
3. `∀ x : ℂ, ‖x‖ = ‖critical n c‖ → ∃ R ∈ Icc (δ₀ * ‖critical n c‖) (2 * δ₀ * ‖critical n c‖), ∀ j < m, η_h * R ≤ |dist (critical j c) x - R|`. -/
public theorem infiniteReturns_not_ample_earlySplit_pair_and_core_hole
    {B ε δ₀ : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4) :
    ∃ (T η σ η_h : ℝ), 1 ≤ T ∧ 0 < η ∧ 0 < σ ∧ σ ≤ 3 ∧ 0 < η_h ∧
      ∀ {c : ℂ} {A δ : ℝ} {q : ℕ},
        Renorm.InfiniteReturns c → ¬Ample c → 0 < δ → 0 < A → 0 < q →
        ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
          ∀ m : ℕ, n + 1 ≤ q * (m + 1) →
            Surgery.WideFlat.Shield c m ‖critical n c‖ B →
            (∃ i, ∃ j < m, ∃ k, Surgery.EarlySplit.Pair c n i j k T η ε) ∧
            (∃ k ≤ m, Gap.RigidReturn.Extension.Base c k (σ * ‖critical n c‖) ∧
              ∀ j < m, ‖critical j c‖ ≤ 3 * ‖critical n c‖ → j < k) ∧
            (∀ x : ℂ, ‖x‖ = ‖critical n c‖ →
              ∃ R ∈ Icc (δ₀ * ‖critical n c‖) (2 * δ₀ * ‖critical n c‖),
                ∀ j < m, η_h * R ≤ |dist (critical j c) x - R|) := by
  obtain ⟨T, η, hT, hη, hpair⟩ := Surgery.EarlySplit.pair hB hε
  obtain ⟨σ, hσ0, hσ3, hcore⟩ := Surgery.EarlySplit.core hB
  obtain ⟨η_h, hηh0, hhole⟩ := Surgery.EarlySplit.hole hB hδ₀ hδ₀_le
  refine ⟨T, η, σ, η_h, hT, hη, hσ0, hσ3, hηh0, ?_⟩
  intro c A δ q hinf hnotA hδ hA hq
  filter_upwards [hpair hinf hnotA hδ hA hq] with n hn hdyn hgain m hm hsh
  have hrc : 0 < ‖critical n c‖ := norm_pos_iff.mpr (hinf.no_center n)
  exact ⟨hn hdyn hgain m hm hsh,
    hcore hinf.exceptional_mem.2 hrc hsh,
    fun x hx => hhole hinf hrc hsh hx⟩

/-- Original Theorem 3 (Cell 1 `StrictInteriorMacroscopicWindowPeer` Early-Split Lock):
On every `InfiniteReturns c ∧ ¬Ample c` with `StrictInteriorMacroscopicWindowPeer c`, along its
witnessing sequence `(ε₀, U, r)` (where `ε₀ ≤ Contacts.gain c (period (U k) - 1)` holds
unconditionally at every active scale): for every `B ≥ 1`, `ε > 0`, there exist `T ≥ 1, η > 0`
such that for every `A > 0, q > 0`, eventually at every active scale `k` with
`‖dyn c (period (U k))‖ ≤ A`, any prefix `WideFlat.Shield` at `m` with
`period (U k) ≤ q * (m + 1)` forces an `EarlySplit.Pair c (period (U k) - 1) i j k' T η ε`
(strictly earlier weak return `2 * i < period (U k) - 1` with `‖dyn c (i + 1)‖ ≤ ε * A` and
`Sweep.Branches.Local`). -/
public theorem strictInterior_earlySplit_pair_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    ∃ (ε₀ : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
      0 < ε₀ ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop, 0 < r k ∧ 2 ≤ period (U k) ∧
        dist c (central (U k)).val ≤ (4 / (1 + ε₀)) * r k ∧
        ε₀ ≤ Contacts.gain c (period (U k) - 1)) ∧
      ∀ {B ε : ℝ}, 1 ≤ B → 0 < ε →
        ∃ T η : ℝ, 1 ≤ T ∧ 0 < η ∧
          ∀ {A : ℝ} {q : ℕ}, 0 < A → 0 < q →
            ∀ᶠ k : ℕ in atTop,
              0 < r k →
              dist c (central (U k)).val ≤ (4 / (1 + ε₀)) * r k →
              ‖dyn c (period (U k))‖ ≤ A →
              ∀ m : ℕ, period (U k) ≤ q * (m + 1) →
                Surgery.WideFlat.Shield c m ‖critical (period (U k) - 1) c‖ B →
                ∃ i, ∃ j < m, ∃ k',
                  Surgery.EarlySplit.Pair c (period (U k) - 1) i j k' T η ε := by
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  obtain ⟨ε₀, U, r, hε₀, hwin, hr0, hper, hfreq, _⟩ :=
    strictInteriorMacroscopicWindowPeer_prefixPacking_and_barrier_lock hna hnotA hsi
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop := by
    rw [Filter.tendsto_atTop] at hper ⊢
    intro b
    filter_upwards [hper (b + 1)] with k hk
    omega
  have hgain_ev : ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε₀)) * r k →
      2 ≤ period (U k) ∧ ε₀ ≤ Contacts.gain c (period (U k) - 1) := by
    filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2)] with k hwk hpk hrk hdist
    refine ⟨hpk, ?_⟩
    have hclear : Schottky.clear c (4 * r k) (period (U k) - 1) := by
      intro t ht i hi
      have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
        rw [Metric.mem_ball] at ht ⊢
        have htri := dist_triangle t c (central (U k)).val
        have hlt1 : 4 / (1 + ε₀) < 4 := by
          rw [div_lt_iff₀ (by linarith : 0 < 1 + ε₀)]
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
    have hprox_cur : Contacts.proximity c (period (U k) - 1) ≤ dist c (central (U k)).val :=
      (Contacts.closest_spec c (period (U k) - 1)).2 (U k) (by omega)
    have hprox_pos : 0 < Contacts.proximity c (period (U k) - 1) :=
      Contacts.proximity_pos hna (period (U k) - 1)
    have h1e_pos : 0 < 1 + ε₀ := by linarith
    have hmul : (1 + ε₀) * Contacts.proximity c (period (U k) - 1) ≤
        Contacts.proximity c (period (U k) - 2) := by
      have h1 : (1 + ε₀) * dist c (central (U k)).val ≤ 4 * r k := by
        have h2 := mul_le_mul_of_nonneg_left hdist h1e_pos.le
        have h3 : (1 + ε₀) * (4 / (1 + ε₀) * r k) = 4 * r k := by field_simp
        linarith
      have h4 : (1 + ε₀) * Contacts.proximity c (period (U k) - 1) ≤
          (1 + ε₀) * dist c (central (U k)).val :=
        mul_le_mul_of_nonneg_left hprox_cur h1e_pos.le
      linarith
    have hsub2 : period (U k) - 1 - 1 = period (U k) - 2 := by omega
    unfold Contacts.gain
    rw [hsub2]
    have hdiv : 1 + ε₀ ≤ Contacts.proximity c (period (U k) - 2) /
        Contacts.proximity c (period (U k) - 1) :=
      (le_div_iff₀ hprox_pos).mpr hmul
    linarith
  refine ⟨ε₀, U, r, hε₀, hr0, hper, hfreq, ?_⟩
  intro B ε hB hε
  obtain ⟨T, η, hT, hη, hpair⟩ := Surgery.EarlySplit.pair hB hε
  refine ⟨T, η, hT, hη, ?_⟩
  intro A q hA hq
  filter_upwards [hgain_ev, hper_sub.eventually (hpair hinf hnotA hε₀ hA hq)] with
    k hgk hpk hrk hdist hdyn m hm hsh
  obtain ⟨h2, hgain⟩ := hgk hrk hdist
  have hsub1 : period (U k) - 1 + 1 = period (U k) := by omega
  rw [hsub1] at hpk
  exact hpk hdyn hgain m hm hsh

/-- Original Theorem 4 (Unconditional Shielded Backward-Inverse Cubic Derivative Floor — NO
`¬Ample`, NO `Low`):
For every `B ≥ 1`, `T ≥ 1`, `ε > 0`, there exists `θ > 0` such that on every `InfiniteReturns c`,
at every `Gap.Shielded c k B` return and every earlier comparable-scale return `n ≤ k`
(`‖critical n c‖ ≤ T * ‖critical k c‖`) carrying a `Backward.Inverse` disk of radius
`R ≥ ε * ‖critical k c‖` of length `m ≤ n`:
`θ * ((m : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖`. -/
public theorem infiniteReturns_shielded_backward_inverse_cubic_floor
    {B T ε : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {k n m : ℕ} {R : ℝ},
        Renorm.InfiniteReturns c →
        Gap.Shielded c k B →
        n ≤ k →
        ‖critical n c‖ ≤ T * ‖critical k c‖ →
        ε * ‖critical k c‖ ≤ R →
        m ≤ n →
        Backward.Inverse c (critical n c) (critical (n - m) c) m R →
        θ * ((m : ℝ) + 1) ^ 3 < ((n : ℝ) + 1) ^ 3 * ‖dyn c (n + 1)‖ :=
  Gap.RigidReturn.Sweep.Branches.Power.terminal hB hT hε

/-- Original Theorem 5 (Upgraded Exact 5-Cell Equivalence with Simultaneous Matched-Guided
Avoidance, Coupled-Branch Separation, and `TubeQuiet` Gain Vanishing):
Upgrades Pass 158's `volume_infiniteReturns_eq_zero_iff_fivefold_timegap_avoid_cells` by attaching
the universal `RescaleMatchedAvoid` + `Coupled.Apart` + `TubeQuiet` matched-guided branch lock
to all 5 open cells. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_matched_avoid_early_split_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_timegap_avoid_cells]
  obtain ⟨η, hη0, hη1, hmatch⟩ :=
    infiniteReturns_not_ample_matched_guided_simultaneous_avoid_and_coupled_apart
  have h1 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} := by
    ext c; constructor
    · rintro ⟨hinf, hrem, hfix, hmac, hsb, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hn12, hnest, hsh, hav⟩
      exact ⟨hinf, hrem, hfix, hmac, hsb, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hn12, hnest, hsh, hav,
        ⟨η, hη0, hη1, fun hδ hr hγ hT hε => hmatch hinf hnotA hδ hr hγ hT hε⟩⟩
    · rintro ⟨hinf, hrem, hfix, hmac, hsb, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hn12, hnest, hsh, hav, _⟩
      exact ⟨hinf, hrem, hfix, hmac, hsb, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hn12, hnest, hsh, hav⟩
  have h2 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} := by
    ext c; constructor
    · rintro ⟨hinf, hrem, hfix, hmic, hzd, hnotA, hpp, hsync, hn12, hnest, hsh, hav⟩
      exact ⟨hinf, hrem, hfix, hmic, hzd, hnotA, hpp, hsync, hn12, hnest, hsh, hav,
        ⟨η, hη0, hη1, fun hδ hr hγ hT hε => hmatch hinf hnotA hδ hr hγ hT hε⟩⟩
    · rintro ⟨hinf, hrem, hfix, hmic, hzd, hnotA, hpp, hsync, hn12, hnest, hsh, hav, _⟩
      exact ⟨hinf, hrem, hfix, hmic, hzd, hnotA, hpp, hsync, hn12, hnest, hsh, hav⟩
  have h3 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} := by
    ext c; constructor
    · rintro ⟨hinf, hrem, humc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA, hpp, hsync, hn12, hnest, hsh, hav⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA, hpp, hsync, hn12, hnest, hsh, hav,
        ⟨η, hη0, hη1, fun hδ hr hγ hT hε => hmatch hinf hnotA hδ hr hγ hT hε⟩⟩
    · rintro ⟨hinf, hrem, humc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA, hpp, hsync, hn12, hnest, hsh, hav, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA, hpp, hsync, hn12, hnest, hsh, hav⟩
  have h4 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} := by
    ext c; constructor
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav,
        ⟨η, hη0, hη1, fun hδ hr hγ hT hε => hmatch hinf hnotA hδ hr hγ hT hε⟩⟩
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, _⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav⟩
  have h5 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} := by
    ext c; constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav,
        ⟨η, hη0, hη1, fun hδ hr hγ hT hε => hmatch hinf hnotA hδ hr hγ hT hε⟩⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav⟩
  rw [h1, h2, h3, h4, h5]

end

end MandelbrotArea.QuadTransferKoebeMatchedAvoidEarlySplitBridge
