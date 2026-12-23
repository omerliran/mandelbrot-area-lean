module

public import MandelbrotArea.QuadTransferKoebeVisitSingleTubeQuietBridge
public import MandelbrotArea.RimReturnGapTimeEquivalent
public import MandelbrotArea.RimReturnGapTimeFree
public import MandelbrotArea.RimReturnGapTimeLanding
public import MandelbrotArea.RimReturnGapTimeSpacing
public import MandelbrotArea.RimReturnGapTimeClear
public import MandelbrotArea.RimReturnGapTimeComparable
public import MandelbrotArea.RimReturnGapTimeAvoid
public import MandelbrotArea.RimReturnGapTimeSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 158: Unconditional `TimeGap.Often Early` vs `TimeGap.Expandable` 5-Lock Dichotomy,
# Universal Shielded Precritical Avoidance (`TimeGap.avoid`), and `At`-Cardinality Cap

1. **Unconditional `TimeGap.Often Early` vs `TimeGap.Expandable` Structural Dichotomy
   (NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):**
   For every `Renorm.InfiniteReturns c`, `B ≥ 1`, and predicate `P : ℕ → Prop`, either:
   - **(Branch A):** All three equivalent clustering modes hold simultaneously:
     `Often P c B Early ∧ Often P c B Last ∧ Often P c B Neighbors`; OR
   - **(Branch B):** `Expandable P c B` holds together with FIVE simultaneous uniform locks:
     (i) `Lower c n T K D` landing lock (`RimReturnGapTimeLanding.landing`);
     (ii) `Spaced c n m T A` separation lock (`RimReturnGapTimeSpacing.spacing`);
     (iii) `Budget c n m T K A` + `TimeGap.clear` linear precritical-root separation;
     (iv) explicit pointwise factor-12 `Slow c z q ... 12` witness at every eventual `P n ∧ Shielded c n B`
          (`RimReturnGapTimeComparable.comparable`);
     (v) uniform `TimeGap.At` cardinality cap (`I.card ≤ m` eventually for every `T ≥ 1`, via `Often.of_many`).

2. **Universal Shielded Precritical-Root Quadratic Separation (`TimeGap.avoid` — Unconditional,
   NO `¬Early`, NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):**
   Combines Pass 155–156's universal `Shielded c n B₀` return supply with `RimReturnGapTimeAvoid.avoid`.

3. **Universal `TimeGap.Expandable` → `At`-Cardinality Cap Corollary (`not_often_early_kills_many`).**

4. **Diagnostic on `Missing`-Gated Prebuilt Families (`RimReturnPackets`, `RimReturnStopGrowth`,
   `RimReturnShape*`):** Records that Pass 154's `¬Missing c ∧ PersistentPairs c` renders them
   vacuously bypassed on all 5 open cells.

5. **Upgraded Exact 5-Cell Reduction:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_visit_single_tube_quiet_cells` to
   `volume_infiniteReturns_eq_zero_iff_fivefold_timegap_avoid_cells`.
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
open MandelbrotArea.QuadTransferKoebeVisitSingleTubeQuietBridge

namespace MandelbrotArea.QuadTransferKoebeTimeGapExpandableAvoidBridge
noncomputable section

/-- Original Theorem 1 (Unconditional `TimeGap.Often Early` vs `TimeGap.Expandable` 5-Lock
Structural Dichotomy — NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):
For every `Renorm.InfiniteReturns c`, `B ≥ 1`, and predicate `P : ℕ → Prop`:
- Either `Often P c B Early ∧ Often P c B Last ∧ Often P c B Neighbors`,
- Or `Expandable P c B` holds together with uniform `Lower`, `Spaced`, `Budget` + `clear`,
  pointwise factor-12 `Slow` witnesses, and uniform `TimeGap.At` cardinality caps. -/
public theorem infiniteReturns_timeGap_early_or_expandable_structural_dichotomy
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) {B : ℝ} (hB : 1 ≤ B) (P : ℕ → Prop) :
    (Gap.TimeGap.Often P c B Gap.TimeGap.Early ∧
      Gap.TimeGap.Often P c B Gap.TimeGap.Last ∧
      Gap.TimeGap.Often P c B Gap.TimeGap.Neighbors) ∨
    (Gap.TimeGap.Expandable P c B ∧
      (∀ {T K : ℝ}, 1 ≤ T → 1 ≤ K → ∃ D : ℝ, 1 ≤ D ∧
        ∀ᶠ n : ℕ in atTop, P n → Gap.Shielded c n B → Gap.TimeGap.Lower c n T K D) ∧
      (∀ {T A : ℝ}, 1 ≤ T → 1 ≤ A → ∃ m : ℕ, 0 < m ∧
        ∀ᶠ n : ℕ in atTop, P n → Gap.Shielded c n B → Gap.TimeGap.Spaced c n m T A) ∧
      (∀ {T K : ℝ}, 1 ≤ T → 1 ≤ K → ∃ m : ℕ, ∃ A δ : ℝ, 0 < m ∧ 1 ≤ A ∧ 0 < δ ∧
        ∀ᶠ n : ℕ in atTop, P n → Gap.Shielded c n B →
          Gap.TimeGap.Budget c n m T K A ∧
          ∀ {y : ℂ} {i k : ℕ}, k + i ≤ n → (quad c)^[k] y = 0 → ‖y‖ ≤ T * ‖critical n c‖ →
            δ * ‖critical n c‖ ≤ dist (critical i c) y) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, P n → Gap.Shielded c n B →
        ∃ q : ℕ, 0 < q ∧ q ≤ n + 1 ∧ ∃ z : ℂ, ‖z‖ ≤ 6 * 10 ^ 60 * ‖critical n c‖ ∧
          Slow c z q C 12) ∧
      (∀ {T : ℝ}, 1 ≤ T → ∃ m : ℕ, 0 < m ∧
        ∀ᶠ n : ℕ in atTop, P n → Gap.Shielded c n B →
          ∀ I : Finset ℕ, Gap.TimeGap.At c n T I → I.card ≤ m)) := by
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  by_cases ho : Gap.TimeGap.Often P c B Gap.TimeGap.Early
  · left
    have hlast := ho.last hna hB
    exact ⟨ho, hlast, hlast.neighbors⟩
  · right
    have hnot_early : ∀ L : ℝ, 1 ≤ L → ∃ m : ℕ, 0 < m ∧
        ∀ᶠ n : ℕ in atTop, P n → Gap.Shielded c n B → ¬Gap.TimeGap.Early c n m L := by
      intro L hL
      by_contra hAll
      push Not at hAll
      apply ho
      refine ⟨L, hL, fun m hm => ?_⟩
      exact hAll m hm
    refine ⟨(Gap.TimeGap.branches hna hB).mp ho, ?_, ?_, ?_, ?_, ?_⟩
    · intro T K hT hK
      exact Gap.TimeGap.landing hna hB hT hK ho
    · intro T A hT hA
      exact Gap.TimeGap.spacing hna hB hT hA ho
    · intro T K hT hK
      have hL1 : 1 ≤ 16 * (T + 1) + 8 * K * T := by nlinarith
      obtain ⟨m, hm, hev1⟩ := hnot_early (16 * (T + 1) + 8 * K * T) hL1
      have hL2 : 1 ≤ 16 * (T + 1) := by linarith
      obtain ⟨m2, hm2, hev2⟩ := hnot_early (16 * (T + 1)) hL2
      obtain ⟨A, hA, hbud⟩ := Gap.TimeGap.budget hB hm hT hK
      obtain ⟨δ, hδ, hclr⟩ := Gap.TimeGap.clear hB hm2 hT
      refine ⟨m, A, δ, hm, hA, hδ, ?_⟩
      filter_upwards [hev1, hev2] with n h1 h2 hPn hsh
      refine ⟨hbud hna hsh (h1 hPn hsh), ?_⟩
      intro y i k hki hy hyT
      exact hclr hna hsh (h2 hPn hsh) hki hy hyT
    · have hfac : 1 ≤ Gap.TimeGap.factor := by unfold Gap.TimeGap.factor; norm_num
      obtain ⟨m, hm, hev⟩ := hnot_early Gap.TimeGap.factor hfac
      refine ⟨_, ?_, hev.mono (fun n hn hPn hsh => Gap.TimeGap.comparable hinf hB hm hsh (hn hPn hsh))⟩
      have hst : 0 < Gap.TimeGap.steep m := by unfold Gap.TimeGap.steep; positivity
      have hsc : 0 < Rescaling.Span.scaleCost := lt_of_lt_of_le zero_lt_one Rescaling.Span.scale_one
      positivity
    · intro T hT
      by_contra hAll
      push Not at hAll
      have hmany : Gap.TimeGap.Often P c B Gap.TimeGap.Many := by
        refine ⟨T, hT, fun m hm => ?_⟩
        exact (hAll m hm).mono (fun n ⟨hPn, hsh, I, hAt, hcard⟩ => ⟨hPn, hsh, I, hAt, hcard⟩)
      exact ho (hmany.of_many hna hB)

/-- Original Theorem 2 (Universal Shielded Precritical-Root Quadratic Separation — Unconditional,
NO `¬Early`, NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):
There exist universal constants `B₀ ≥ 1, δ > 0` such that on every `c` with
`Renorm.InfiniteReturns c`:
1. Infinitely many returns `n` satisfy `‖critical n c‖ < r` and `Gap.Shielded c n B₀` for all `r > 0`;
2. At every `Gap.Shielded c n B₀` return `n`, every precritical root `(quad c)^[k] y = 0` and
   every `i` with `k + i ≤ n` obeys `δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y`. -/
public theorem infiniteReturns_universal_shielded_precritical_avoidance :
    ∃ B₀ δ : ℝ, 1 ≤ B₀ ∧ 0 < δ ∧
      (∀ {c : ℂ}, Renorm.InfiniteReturns c → ∀ r : ℝ, 0 < r →
        ∃ᶠ n : ℕ in atTop, ‖critical n c‖ < r ∧ Gap.Shielded c n B₀) ∧
      (∀ {c y : ℂ} {n i k : ℕ}, c ∉ attracting → Gap.Shielded c n B₀ →
        k + i ≤ n → (quad c)^[k] y = 0 →
        δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) := by
  obtain ⟨B₀, hB₀, hsup, _⟩ := infiniteReturns_universal_shielded_sweep_count_hole_finite_deep_floor
  obtain ⟨δ, hδ, havoid⟩ := Gap.TimeGap.avoid hB₀
  exact ⟨B₀, δ, hB₀, hδ, hsup, fun hna hsh hki hy => havoid hna hsh hki hy⟩

/-- Original Theorem 3 (Universal `TimeGap.avoid` at Every `B ≥ 1` — All 5 Open Cells):
For every `c ∉ attracting` and every `B ≥ 1`, there exists `δ > 0` (independent of `c, n, i, k, y`)
such that every `Gap.Shielded c n B` return separates every precritical root `(quad c)^[k] y = 0`
with `k + i ≤ n` from `critical i c` by at least `δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖`. -/
public theorem not_attracting_shielded_precritical_avoidance
    {c : ℂ} (hna : c ∉ attracting) :
    ∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
      ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
        δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y := by
  intro B hB
  obtain ⟨δ, hδ, havoid⟩ := Gap.TimeGap.avoid hB
  exact ⟨δ, hδ, fun hsh hki hy => havoid hna hsh hki hy⟩

/-- Original Theorem 4 (Diagnostic Bypass of `Missing`-Gated Prebuilt Families — All 5 Cells):
On every `c` with `Renorm.InfiniteReturns c` and `¬Ample c`, `¬Missing c ∧ PersistentPairs c`
holds (Pass 154), so all `Missing c` / `¬PersistentPairs c` prebuilt families (`RimReturnPackets`,
`RimReturnStopGrowth`, `RimReturnShapeEntry/Factor/Guard/Restore/Slope`) are vacuously bypassed. -/
public theorem infiniteReturns_not_ample_missing_families_vacuous_diagnostic
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c) :
    ¬Ramified.Landing.FullPull.Missing c ∧ Ramified.Landing.FullPull.PersistentPairs c := by
  exact infiniteReturns_not_ample_uniform_persistentPairs_collapse.1 hinf hnotA

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction of `volume {c | InfiniteReturns c} = 0`):
Upgrades all 5 open cells of `volume_infiniteReturns_eq_zero_iff_fivefold_visit_single_tube_quiet_cells`
with the unconditional `TimeGap.avoid` precritical-root quadratic separation lock. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_timegap_avoid_cells :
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} = 0 ∧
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} = 0 ∧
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} = 0 ∧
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} = 0 ∧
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_visit_single_tube_quiet_cells]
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} =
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, hno12, hnest, hq⟩
      exact ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, hno12, hnest, hq,
        not_attracting_shielded_precritical_avoidance hinf.exceptional_mem.2⟩
    · rintro ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, hno12, hnest, hq, _⟩
      exact ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, hno12, hnest, hq⟩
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} =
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, hno12, hnest, hq⟩
      exact ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, hno12, hnest, hq,
        not_attracting_shielded_precritical_avoidance hinf.exceptional_mem.2⟩
    · rintro ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, hno12, hnest, hq, _⟩
      exact ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, hno12, hnest, hq⟩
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} =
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, hno12, hnest, hq⟩
      exact ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, hno12, hnest, hq,
        not_attracting_shielded_precritical_avoidance hinf.exceptional_mem.2⟩
    · rintro ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, hno12, hnest, hq, _⟩
      exact ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, hno12, hnest, hq⟩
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} =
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq⟩
      exact ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq,
        not_attracting_shielded_precritical_avoidance hinf.exceptional_mem.2⟩
    · rintro ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq, _⟩
      exact ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq⟩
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
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ)} =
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq⟩
      exact ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq,
        not_attracting_shielded_precritical_avoidance hinf.exceptional_mem.2⟩
    · rintro ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq, _⟩
      exact ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest, hq⟩
  rw [h1, h2, h3, h4, h5]

end
end MandelbrotArea.QuadTransferKoebeTimeGapExpandableAvoidBridge
