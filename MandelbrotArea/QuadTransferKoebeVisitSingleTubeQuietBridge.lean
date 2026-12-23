module

public import MandelbrotArea.QuadTransferKoebeSweepStrongRotorRigidBridge
public import MandelbrotArea.RimReturnGapTubeQuiet
public import MandelbrotArea.RimReturnGapSweepWindow
public import MandelbrotArea.RimReturnGapVisitWindow
public import MandelbrotArea.RimReturnGapVisitHit
public import MandelbrotArea.RimReturnGapSweepShielded
public import MandelbrotArea.RimReturnGapTimeSupply
public import MandelbrotArea.RimReturnGapTimeUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 157: Pure `ContactsAtScale.Single` Collapse (Killing `Dense`), Exact-Index `TubeQuiet`
# Vanishing (`¬Shielded` & `¬Guided` on Cell 1 `StrictInterior`), and `TimeUniform` Lock

1. **Unconditional Elimination of `ContactsAtScale.Dense` & Pure `Single` + `Sweep.Split` Collapse
   (All 5 Open Cells):**
   Fuses `RimReturnGapSweepShielded.shielded`, `RimReturnGapVisitHit.Hit.interior`,
   `RimReturnGapVisitWindow.window`, and `RimReturnGapSweepWindow.fixed_gain`.
   For every `B ≥ 1, δ > 0, m ≥ 1, k ≥ 1`, `SweepShielded.shielded` produces `(d, ε)` killing
   `ContactsAtScale.Dense c n m T d ε` at EVERY `Shielded c n B` return `n` of any
   `InfiniteReturns c`. Plugging this `(d, ε)` into `RimReturnGapVisitWindow.window` collapses
   `Single ∨ Dense` unconditionally to **pure `ContactsAtScale.Single c n m (2 * T) K`**, paired
   simultaneously with `Sweep.Split` from `RimReturnGapSweepWindow.fixed_gain`.

2. **Exact-Index `TubeQuiet` `Contacts.gain` Vanishing on Shielded & Guided Returns (All 5 Cells):**
   Uses `RimReturnGapTubeQuiet.quiet` (exact same index `n`) and `Guided.shielded` to prove that
   on every `c ∈ exceptional` with `¬Ample c`, `Contacts.gain c n → 0` along every `Shielded c n B`
   sequence (`B ≥ 1`) and every `Guided c m n L η` sequence (`η ∈ (0, 1)`).

3. **Cell 1 `StrictInteriorMacroscopicWindowPeer` Exact-Index `¬Shielded` & `¬Guided` Lock:**
   Confronts `RimReturnGapTubeQuiet.quiet` with `StrictInteriorMacroscopicWindowPeer`'s exact-index
   gain lower bound `ε ≤ Contacts.gain c (period (U k) - 1)` to prove that for EVERY `B ≥ 1` and
   EVERY `η ∈ (0, 1)`, eventually along every active strict-interior scale `k`,
   `¬Gap.Shielded c (period (U k) - 1) B` and `¬∃ m L, Gap.Guided c m (period (U k) - 1) L η`.

4. **`TimeSupply` Diagnostic & Unconditional `TimeUniform.fixed` Lock (All 5 Open Cells):**
   Records that Pass 155's `∃ A > 0, Landing.Supply c A` vacuously bypasses `TimeSupply.no_supply`
   and `all_last` on `¬Ample c`, while `RimReturnGapTimeUniform.fixed` still fires unconditionally
   whenever `Many c n m T` occurs infinitely often for all `m`.

5. **Upgraded Exact 5-Cell Reduction:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_sweep_rotor_nested_cells` to
   `volume_infiniteReturns_eq_zero_iff_fivefold_visit_single_tube_quiet_cells`.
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
open MandelbrotArea.QuadTransferKoebePersistentPairsAreaReachBridge
open MandelbrotArea.QuadTransferKoebeSynchronizedSupplySignCrossBridge
open MandelbrotArea.QuadTransferKoebeSweepStrongRotorRigidBridge

namespace MandelbrotArea.QuadTransferKoebeVisitSingleTubeQuietBridge
noncomputable section

/-- Original Theorem 1 (Unconditional Elimination of `ContactsAtScale.Dense` & Pure `Single` +
`Sweep.Split` Collapse — All 5 Open Cells):
For every `B ≥ 1`, `δ > 0`, `m ≥ 1`, `q : ℕ`, and `k ≥ 1`, there exist universal constants
`T ≥ 1, K > 0, T₁ ≥ 1, δ₁ > 0` such that on every `c` with `Renorm.InfiniteReturns c` and `¬Ample c`,
eventually for all `n`, whenever `Gap.Shielded c n B` and
`(1 + δ) * Contacts.proximity c (k * (n + 1) - 1) ≤ Contacts.proximity c (n - 1)`,
BOTH `Gap.ContactsAtScale.Single c n m (2 * T) K` (with `Dense` unconditionally eliminated via
`SweepShielded.shielded` + `Hit.interior`) AND
`∃ m₀ : ℕ, q * (m₀ + 1) ≤ n + 1 ∧ ∃ i, Gap.RigidReturn.Sweep.Split c n m₀ i T₁ δ₁` hold. -/
public theorem infiniteReturns_not_ample_shielded_fixed_gain_pure_single_and_split
    {B δ : ℝ} {m q k : ℕ} (hB : 1 ≤ B) (hδ : 0 < δ) (hm : 1 ≤ m) (hk : 0 < k) :
    ∃ T K T₁ δ₁ : ℝ, 1 ≤ T ∧ 0 < K ∧ 1 ≤ T₁ ∧ 0 < δ₁ ∧
      ∀ {c : ℂ}, Renorm.InfiniteReturns c → ¬Ample c →
        ∀ᶠ n : ℕ in atTop,
          Gap.Shielded c n B →
          (1 + δ) * Contacts.proximity c (k * (n + 1) - 1) ≤ Contacts.proximity c (n - 1) →
          Gap.ContactsAtScale.Single c n m (2 * T) K ∧
          ∃ m₀ : ℕ, q * (m₀ + 1) ≤ n + 1 ∧ ∃ i : ℕ, Gap.RigidReturn.Sweep.Split c n m₀ i T₁ δ₁ := by
  obtain ⟨T, hT, hwin⟩ := Gap.ContactsAtScale.window hB hδ m hk
  obtain ⟨d, ε, hd, hε, hsh⟩ := Gap.RigidReturn.Sweep.shielded hB hT
  obtain ⟨K, hK, hwinK⟩ := hwin d ε hd hε
  obtain ⟨T₁, δ₁, hT₁, hδ₁, hsplit⟩ := Gap.RigidReturn.Sweep.fixed_gain hB q hδ hk
  refine ⟨T, K, T₁, δ₁, hT, hK, hT₁, hδ₁, ?_⟩
  intro c hinf hnotA
  filter_upwards [hwinK hinf.exceptional_mem.2 hnotA, hsplit hinf hnotA] with n hwn hsp hshn hprox
  refine ⟨?_, hsp hshn hprox⟩
  rcases hwn hshn hprox with hsingle | hdense
  · exact hsingle
  · exfalso
    obtain ⟨z, hz, hfloor⟩ := hsh hinf hshn
    obtain ⟨j, hjm, R, g, v, hHit, hlo, hR, hlt⟩ := hdense z hz
    have hjn : j ≤ n := by
      have h1 : j + 1 ≤ m * (j + 1) := Nat.le_mul_of_pos_left (j + 1) hm
      omega
    have hhi : dist (critical j c) (critical n c) ≤ z * ‖critical n c‖ :=
      (hHit.interior.le).trans hR
    have hge : ε ≤ ‖critical n c‖ * ‖dyn c j‖ := hfloor j hjn hlo hhi
    linarith

/-- Original Theorem 2 (Exact-Index `TubeQuiet` `Contacts.gain` Vanishing on Shielded & Guided
Returns — All 5 Open Cells):
On every `c ∈ exceptional` with `¬Ample c`:
1. For every `B ≥ 1` and `δ > 0`, eventually `Gap.Shielded c n B → Contacts.gain c n < δ`;
2. For every `η ∈ (0, 1)` and `δ > 0`, eventually `(∃ m L, Gap.Guided c m n L η) → Contacts.gain c n < δ`. -/
public theorem not_ample_shielded_and_guided_contacts_gain_vanishing
    {c : ℂ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c) :
    (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
      ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
    (∀ {η δ : ℝ}, 0 < η → η < 1 → 0 < δ →
      ∀ᶠ n : ℕ in atTop, (∃ m L, Gap.Guided c m n L η) → Contacts.gain c n < δ) := by
  refine ⟨fun {B δ} hB hδ => Gap.PhaseTube.quiet hexc hnotA hB hδ, ?_⟩
  intro η δ hη0 hη1 hδ
  have hst := Gap.stretch_one hη0 hη1
  have hB : 1 ≤ 4 * stretch (1 - η) ^ 2 := by nlinarith [hst]
  filter_upwards [Gap.PhaseTube.quiet hexc hnotA hB hδ] with n hn hguided
  rcases hguided with ⟨m, L, hg⟩
  exact hn hg.shielded

/-- Original Theorem 3 (Cell 1 `StrictInteriorMacroscopicWindowPeer` Exact-Index `¬Shielded` &
`¬Guided` Lock):
On every `c ∈ exceptional` with `¬Ample c` and `StrictInteriorMacroscopicWindowPeer c`, along the
witnessing sequence `(ε, U, r)`:
1. For EVERY `B ≥ 1`, eventually for every active scale `k` (`0 < r k ∧ dist c (central (U k)) ≤ (4/(1+ε)) * r k`),
   `¬Gap.Shielded c (period (U k) - 1) B` (at the EXACT index `period (U k) - 1`);
2. For EVERY `η ∈ (0, 1)`, eventually for every active scale `k`,
   `¬∃ m L, Gap.Guided c m (period (U k) - 1) L η`. -/
public theorem strictInterior_exact_index_never_shielded_and_never_guided
    {c : ℂ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
      0 < ε ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop, 0 < r k ∧ 2 ≤ period (U k) ∧
        dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
        ε ≤ Contacts.gain c (period (U k) - 1)) ∧
      (∀ {B : ℝ}, 1 ≤ B →
        ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ¬Gap.Shielded c (period (U k) - 1) B) ∧
      (∀ {η : ℝ}, 0 < η → η < 1 →
        ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ¬∃ m L, Gap.Guided c m (period (U k) - 1) L η) := by
  have hna : c ∉ attracting := hexc.2
  obtain ⟨ε, U, r, hε, hwin, hr0, hper, hfreq, _⟩ :=
    strictInteriorMacroscopicWindowPeer_prefixPacking_and_barrier_lock hna hnotA hsi
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop := by
    rw [Filter.tendsto_atTop] at hper ⊢
    intro b
    filter_upwards [hper (b + 1)] with k hk
    omega
  have hgain_ev : ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
      ε ≤ Contacts.gain c (period (U k) - 1) := by
    filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2)] with k hwk hpk hrk hdist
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
      exact hle
    have hprox_pos : 0 < Contacts.proximity c (period (U k) - 1) :=
      Contacts.proximity_pos hna (period (U k) - 1)
    have h1e_pos : 0 < 1 + ε := by linarith
    have hmul : (1 + ε) * Contacts.proximity c (period (U k) - 1) ≤
        Contacts.proximity c (period (U k) - 2) := by
      have h1 : (1 + ε) * dist c (central (U k)).val ≤ 4 * r k := by
        have h2 := mul_le_mul_of_nonneg_left hdist h1e_pos.le
        have h3 : (1 + ε) * (4 / (1 + ε) * r k) = 4 * r k := by field_simp
        linarith
      have h4 : (1 + ε) * Contacts.proximity c (period (U k) - 1) ≤
          (1 + ε) * dist c (central (U k)).val :=
        mul_le_mul_of_nonneg_left hprox_cur h1e_pos.le
      linarith
    have hsub2 : period (U k) - 1 - 1 = period (U k) - 2 := by omega
    unfold Contacts.gain
    rw [hsub2]
    have hdiv : 1 + ε ≤ Contacts.proximity c (period (U k) - 2) /
        Contacts.proximity c (period (U k) - 1) :=
      (le_div_iff₀ hprox_pos).mpr hmul
    linarith
  obtain ⟨hquiet_sh, hquiet_g⟩ := not_ample_shielded_and_guided_contacts_gain_vanishing hexc hnotA
  refine ⟨ε, U, r, hε, hr0, hper, hfreq, ?_, ?_⟩
  · intro B hB
    filter_upwards [hgain_ev, hper_sub.eventually (hquiet_sh hB hε)] with k hgk hqk hrk hdist hsh
    linarith [hgk hrk hdist, hqk hsh]
  · intro η hη0 hη1
    filter_upwards [hgain_ev, hper_sub.eventually (hquiet_g hη0 hη1 hε)] with k hgk hqk hrk hdist hg
    linarith [hgk hrk hdist, hqk hg]

/-- Original Theorem 4 (`TimeSupply` Diagnostic & Unconditional `TimeUniform.fixed` Lock —
All 5 Open Cells):
On every `c` with `Renorm.InfiniteReturns c` and `¬Ample c`:
1. `∃ A : ℝ, 0 < A ∧ Landing.Supply c A` holds (so `TimeSupply.no_supply` and `TimeSupply.all_last`
   are vacuously bypassed on all 5 open cells);
2. For every predicate `P : ℕ → Prop`, `B ≥ 1`, and `T ≥ 1`, if `Many c n m T` occurs infinitely
   often along `P n ∧ Shielded c n B` for every `m : ℕ`, then `TimeUniform.fixed` yields a uniform
   `L ≥ 1` such that `Early c n m L` holds infinitely often along `P n ∧ Shielded c n B ∧ Many c n m T`
   for every `m > 0`. -/
public theorem infiniteReturns_not_ample_timeSupply_diagnostic_and_many_early_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c) :
    (∃ A : ℝ, 0 < A ∧ Landing.Supply c A) ∧
    (∀ {P : ℕ → Prop} {B T : ℝ}, 1 ≤ B → 1 ≤ T →
      (∀ m : ℕ, ∃ᶠ n : ℕ in atTop, P n ∧ Gap.Shielded c n B ∧ Gap.TimeGap.Many c n m T) →
      ∃ L : ℝ, 1 ≤ L ∧ ∀ m : ℕ, 0 < m →
        ∃ᶠ n : ℕ in atTop, P n ∧ Gap.Shielded c n B ∧
          Gap.TimeGap.Many c n m T ∧ Gap.TimeGap.Early c n m L) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨A, hA, hsup, _⟩, _⟩ :=
      infiniteReturns_not_ample_factor12_synchronized_and_all_passages hinf hnotA
    exact ⟨A, hA, hsup⟩
  · intro P B T hB hT hmany
    exact Gap.TimeGap.fixed hinf.exceptional_mem.2 hB hT hmany

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction of `volume {c | InfiniteReturns c} = 0`):
Upgrades all 5 open cells of `volume_infiniteReturns_eq_zero_iff_fivefold_sweep_rotor_nested_cells`
with the exact-index `TubeQuiet` lock (`∀ B ≥ 1, ∀ δ > 0, ∀ᶠ n, Shielded c n B → Contacts.gain c n < δ`). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_visit_single_tube_quiet_cells :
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} = 0 ∧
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} = 0 ∧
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} = 0 ∧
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} = 0 ∧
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_sweep_rotor_nested_cells]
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} =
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, hno12, hnest⟩
      obtain ⟨hq, _⟩ := not_ample_shielded_and_guided_contacts_gain_vanishing hinf.exceptional_mem hnotA
      exact ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, hno12, hnest, hq⟩
    · rintro ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, hno12, hnest, _⟩
      exact ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, hno12, hnest⟩
  have h2 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} =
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, hno12, hnest⟩
      obtain ⟨hq, _⟩ := not_ample_shielded_and_guided_contacts_gain_vanishing hinf.exceptional_mem hnotA
      exact ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, hno12, hnest, hq⟩
    · rintro ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, hno12, hnest, _⟩
      exact ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, hno12, hnest⟩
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} =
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, hno12, hnest⟩
      obtain ⟨hq, _⟩ := not_ample_shielded_and_guided_contacts_gain_vanishing hinf.exceptional_mem hnotA
      exact ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, hno12, hnest, hq⟩
    · rintro ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, hno12, hnest, _⟩
      exact ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, hno12, hnest⟩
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} =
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest⟩
      obtain ⟨hq, _⟩ := not_ample_shielded_and_guided_contacts_gain_vanishing hinf.exceptional_mem hnotA
      exact ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq⟩
    · rintro ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, _⟩
      exact ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest⟩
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} =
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest⟩
      obtain ⟨hq, _⟩ := not_ample_shielded_and_guided_contacts_gain_vanishing hinf.exceptional_mem hnotA
      exact ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq⟩
    · rintro ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, _⟩
      exact ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest⟩
  rw [h1, h2, h3, h4, h5]

end
end MandelbrotArea.QuadTransferKoebeVisitSingleTubeQuietBridge
