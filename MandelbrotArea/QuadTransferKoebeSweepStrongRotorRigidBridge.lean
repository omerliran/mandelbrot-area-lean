module

public import MandelbrotArea.QuadTransferKoebeSynchronizedSupplySignCrossBridge
public import MandelbrotArea.RimReturnGapExtendBase
public import MandelbrotArea.RimReturnGapSweepStrong
public import MandelbrotArea.RimReturnGapSweepHole
public import MandelbrotArea.RimReturnGapSweepFinite
public import MandelbrotArea.RimReturnGapSweepDeep
public import MandelbrotArea.RimReturnGapRigidLimit
public import MandelbrotArea.RimReturnGapRotorLimit
public import MandelbrotArea.RimReturnGapNested
public import MandelbrotArea.RimReturnGapFence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 156: Unconditional `Rotor.Balanced` vs `SweepStrong` Total-Return Cardinality Cap,
# Universal Shielded Sweep-Hole/Finite/Deep-Floor Package, and `RigidReturn.NoTwelve` + `Nested` Lock

1. **Unconditional `Rotor.Balanced` vs `SweepStrong` Total-Return Cardinality Cap Dichotomy
   (NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):**
   Fuses `RimReturnGapRotorLimit.regular`, `RimReturnGapExtendBase.Base.of_guided`, and
   `RimReturnGapSweepStrong.strong`. For every `S ≥ 1`, every `Renorm.InfiniteReturns c`, and
   every restriction `V n k L η`, either:
   - `Rotor.Balanced c k i m L (S^2 + 1) κ ε α` occurs infinitely often along `V ∧ Guided` for every
     `ε ∈ (0, 1]`, OR
   - there exist `d ∈ (0, 1]` and a uniform cardinality cap `M : ℕ` such that eventually for all
     `k` with `V n k L η ∧ Guided c n k L η`, every earlier return `i ≤ k` with
     `‖critical i c‖ ≤ S * L` obeys `d < ‖dyn c (i + 1)‖`, AND the ENTIRE finset `I` of earlier
     returns `i ≤ k` with `‖critical i c‖ ≤ S * L` (with NO derivative hypothesis) has `I.card ≤ M`.

2. **Universal `Low ∧ Guided` Specialization (Universal `A ≥ 1, η ∈ (0, 1)`):**
   Instantiates Theorem 1 on `RimReturnGapSamples.guided_samples`.

3. **Universal Shielded Sweep-Count, Sweep-Hole, Sweep-Finite, and Sweep-Deep Derivative-Floor
   Package (Unconditional — NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):**
   Combines `RimReturnGapSamples.guided_samples` + `Guided.shielded` with `Sweep.count`
   (`SweepStrong.strong`), `Sweep.hole`, `Sweep.finite`, and `Sweep.deep` + `Sweep.depth_floor`.

4. **Diagnostic Collapse of `RigidReturn.NoTwelve` & Unconditional `Gap.Nested` Lock (All 5 Cells):**
   On every `InfiniteReturns c` with `¬Ample c`, Pass 155's `Landing.Supply c A` refutes
   `RigidReturn.NoTwelve c` (so `RigidReturn.alternative` resolves to its first disjunct `Supply`
   and `RigidReturn.uniform_on_disk` is vacuously bypassed), while `RimReturnGapNested.nested` and
   `RimReturnGapNested.guided_coverage` force `Gap.Nested c k m T` eventually along every
   bounded-derivative/shielded or guided positive-gain sequence.

5. **Upgraded Exact 5-Cell Reduction:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_synchronized_supply_signcross_cells` to
   `volume_infiniteReturns_eq_zero_iff_fivefold_sweep_rotor_nested_cells`.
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

namespace MandelbrotArea.QuadTransferKoebeSweepStrongRotorRigidBridge
noncomputable section

/-- Original Theorem 1 (Unconditional `Rotor.Balanced` vs `SweepStrong` Total-Return Cardinality
Cap Dichotomy — NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):
For every `S ≥ 1`, every `c` with `Renorm.InfiniteReturns c`, and every restriction
`V : ℕ → ℕ → ℝ → ℝ → Prop`:
- Either `Gap.Rotor.Balanced c k i m L (S ^ 2 + 1) κ ε α` occurs infinitely often along `V ∧ Guided`
  for every `ε ∈ (0, 1]` (with `κ, α ∈ (0, 1)`),
- Or there exist `d ∈ (0, 1]` and a uniform cardinality bound `M : ℕ` such that eventually for all
  `k`, for every `n, L, η` with `V n k L η ∧ Gap.Guided c n k L η`:
  (1) every earlier iterate `i ≤ k` with `‖critical i c‖ ≤ S * L` obeys `d < ‖dyn c (i + 1)‖`, AND
  (2) the ENTIRE finset `I` of earlier returns `i ≤ k` with `‖critical i c‖ ≤ S * L` (with NO
      derivative lower bound hypothesis on `I`) satisfies `I.card ≤ M`. -/
public theorem infiniteReturns_rotor_balanced_or_sweepStrong_total_return_cap
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) {S : ℝ} (hS : 1 ≤ S)
    (V : ℕ → ℕ → ℝ → ℝ → Prop) :
    (∃ κ α : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ᶠ k : ℕ in atTop, ∃ n L η,
        V n k L η ∧ Gap.Guided c n k L η ∧
        ∃ i m, Gap.Rotor.Balanced c k i m L (S ^ 2 + 1) κ ε α) ∨
    (∃ d : ℝ, ∃ M : ℕ, 0 < d ∧ d ≤ 1 ∧
      ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {L η : ℝ},
        V n k L η → Gap.Guided c n k L η →
        (∀ i ≤ k, ‖critical i c‖ ≤ S * L → d < ‖dyn c (i + 1)‖) ∧
        ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ S * L) → I.card ≤ M) := by
  by_cases hw : ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ᶠ k : ℕ in atTop, ∃ n L η,
      V n k L η ∧ Gap.Guided c n k L η ∧ ∃ j ≤ k + 1, Gap.Rotor.Witness c j L (S ^ 2) d
  · left
    have hT : 1 ≤ S ^ 2 := by nlinarith
    exact Gap.Rotor.regular hT hinf hw
  · right
    push Not at hw
    rcases hw with ⟨d, hd0, hd1, hnotf⟩
    obtain ⟨M, hM⟩ := Gap.RigidReturn.Sweep.strong hS hd0
    refine ⟨d, M, hd0, hd1, ?_⟩
    filter_upwards [hnotf] with k hk
    intro n L η hV hg
    have hfloor : ∀ i ≤ k, ‖critical i c‖ ≤ S * L → d < ‖dyn c (i + 1)‖ := by
      intro i hik hiSL
      by_contra hle
      push Not at hle
      have hL0 : 0 ≤ L := hg.pos.le
      have hdist : dist (critical (i + 1) c) c ≤ (S ^ 2 + d) * L ^ 2 := by
        have hcrit : critical (i + 1) c = (critical i c) ^ 2 + c := by
          rw [critical_eq, Function.iterate_succ_apply', ← critical_eq]
          rfl
        rw [hcrit, Complex.dist_eq, add_sub_cancel_right, norm_pow]
        have hsq : ‖critical i c‖ ^ 2 ≤ (S * L) ^ 2 := by
          nlinarith [norm_nonneg (critical i c)]
        have hadd : (S * L) ^ 2 ≤ (S ^ 2 + d) * L ^ 2 := by
          nlinarith [sq_nonneg L]
        exact hsq.trans hadd
      exact hk n L η hV hg (i + 1) (Nat.succ_le_succ hik) ⟨hle, hdist⟩
    refine ⟨hfloor, ?_⟩
    intro I hI
    refine hM (Gap.RigidReturn.Extension.Base.of_guided hg) hinf ?_
    intro i hiI
    rcases hI i hiI with ⟨hik, hiSL⟩
    exact ⟨hik, hiSL, (hfloor i hik hiSL).le⟩

/-- Original Theorem 2 (Universal `Low ∧ Guided` `Rotor.Balanced` vs `SweepStrong` Total-Return
Cap — Unconditional, All 5 Open Cells):
There exist universal constants `A ≥ 1, η ∈ (0, 1)` such that on every `c` with
`Renorm.InfiniteReturns c` and every `S ≥ 1`, the `Low c A n ∧ Guided c n k L η` sample stream
occurs infinitely often with `‖critical k c‖ < δ` for all `δ > 0`, AND satisfies the
`Rotor.Balanced` vs `SweepStrong` total-return cardinality cap dichotomy. -/
public theorem infiniteReturns_universal_low_guided_rotor_or_sweepStrong_cap :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ η < 1 ∧
      ∀ {c : ℂ}, Renorm.InfiniteReturns c →
        (∀ δ : ℝ, 0 < δ → ∃ᶠ k : ℕ in atTop,
          ‖critical k c‖ < δ ∧ ∃ n L, Visits.Low c A n ∧ Gap.Guided c n k L η) ∧
        ∀ {S : ℝ}, 1 ≤ S →
          (∃ κ α : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < α ∧ α ≤ 1 ∧
            ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ᶠ k : ℕ in atTop, ∃ n L,
              Visits.Low c A n ∧ Gap.Guided c n k L η ∧
              ∃ i m, Gap.Rotor.Balanced c k i m L (S ^ 2 + 1) κ ε α) ∨
          (∃ d : ℝ, ∃ M : ℕ, 0 < d ∧ d ≤ 1 ∧
            ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {L : ℝ},
              Visits.Low c A n → Gap.Guided c n k L η →
              (∀ i ≤ k, ‖critical i c‖ ≤ S * L → d < ‖dyn c (i + 1)‖) ∧
              ∀ I : Finset ℕ, (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ S * L) → I.card ≤ M) := by
  obtain ⟨A, η, hA, hη0, hη1, hsamples⟩ := Gap.guided_samples
  refine ⟨A, η, hA, hη0, hη1, ?_⟩
  intro c hinf
  refine ⟨fun δ hδ => hsamples c hinf δ hδ, ?_⟩
  intro S hS
  let V : ℕ → ℕ → ℝ → ℝ → Prop := fun n _ _ η' => Visits.Low c A n ∧ η' = η
  rcases infiniteReturns_rotor_balanced_or_sweepStrong_total_return_cap hinf hS V with hL | hR
  · left
    rcases hL with ⟨κ, α, hκ0, hκ1, hα0, hα1, hbal⟩
    refine ⟨κ, α, hκ0, hκ1, hα0, hα1, fun ε hε0 hε1 => (hbal ε hε0 hε1).mono ?_⟩
    rintro k ⟨n, L, η', ⟨hlow, rfl⟩, hg, hb⟩
    exact ⟨n, L, hlow, hg, hb⟩
  · right
    rcases hR with ⟨d, M, hd0, hd1, hcap⟩
    refine ⟨d, M, hd0, hd1, ?_⟩
    filter_upwards [hcap] with k hk
    intro n L hlow hg
    exact hk ⟨hlow, rfl⟩ hg

/-- Original Theorem 3 (Universal Shielded Sweep-Count, Sweep-Hole, Sweep-Finite, and Sweep-Deep
Derivative-Floor Package — Unconditional, NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):
There exists a universal `B₀ ≥ 1` such that on every `c` with `Renorm.InfiniteReturns c`:
1. Infinitely many returns `k` satisfy `‖critical k c‖ < δ` and `Gap.Shielded c k B₀` for every `δ > 0`;
2. Every `Gap.Shielded c k B₀` return simultaneously obeys:
   - `Sweep.count` (`SweepStrong.strong`) uniform cardinality cap `I.card ≤ M` on strong close returns;
   - `Sweep.hole` uniform orbit-free annulus `d ∈ [R * ‖critical k c‖, 2 * R * ‖critical k c‖]`;
   - `Sweep.finite` uniform finite strong-return basis `I, J` splitting all other close returns;
   - `Sweep.deep` + `Sweep.depth_floor` uniform isolated radius `R ∈ [4 * ‖critical k c‖, T * ‖critical k c‖]`
     with deep pullback derivative floor `δ₀ ≤ 64 * R * ‖dyn c m‖` for every earlier close return `j < k`. -/
public theorem infiniteReturns_universal_shielded_sweep_count_hole_finite_deep_floor :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      (∀ {c : ℂ}, Renorm.InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
        ∃ᶠ k : ℕ in atTop, ‖critical k c‖ < δ ∧ Gap.Shielded c k B₀) ∧
      (∀ {T δ₀ : ℝ}, 1 ≤ T → 0 < δ₀ → ∃ M : ℕ,
        ∀ {c : ℂ} {k : ℕ} {I : Finset ℕ}, Renorm.InfiniteReturns c → Gap.Shielded c k B₀ →
          (∀ i ∈ I, i ≤ k ∧ ‖critical i c‖ ≤ T * ‖critical k c‖ ∧ δ₀ ≤ ‖dyn c (i + 1)‖) →
          I.card ≤ M) ∧
      (∀ {T R : ℝ}, 1 ≤ T → 0 < R → ∃ ε : ℝ, 0 < ε ∧
        ∀ {c x : ℂ} {k : ℕ}, Renorm.InfiniteReturns c → Gap.Shielded c k B₀ →
          ‖x‖ ≤ T * ‖critical k c‖ →
          ∃ d ∈ Set.Icc (R * ‖critical k c‖) (2 * R * ‖critical k c‖), ∀ j ≤ k,
            ε * ‖critical k c‖ < |dist (critical j c) x - d|) ∧
      (∀ {C : ℝ}, 1 ≤ C →
        ∃ T δ₀ : ℝ, ∃ M : ℕ, 1 ≤ T ∧ 0 < δ₀ ∧ ∀ q : ℕ, ∃ θ : ℝ, ∃ N : ℕ, 0 < θ ∧
          ∀ {c : ℂ} {k : ℕ}, Renorm.InfiniteReturns c → Gap.Shielded c k B₀ →
            ∃ I J : Finset ℕ, I.card ≤ M ∧ J.card ≤ N ∧
              (∀ m ∈ I, m ≤ k ∧ ‖critical m c‖ ≤ T * C * ‖critical k c‖ ∧ δ₀ ≤ ‖dyn c (m + 1)‖) ∧
              (∀ n ∈ J, n ≤ k ∧ ‖critical n c‖ ≤ C * ‖critical k c‖ ∧ θ ≤ ‖dyn c (n + 1)‖) ∧
              ∀ n ≤ k, ‖critical n c‖ ≤ C * ‖critical k c‖ → n ∉ J →
                ∃ m ∈ I, q * (m + 1) ≤ n + 1 ∧ ∃ i, Gap.RigidReturn.Sweep.Split c n m i T δ₀) ∧
      (∀ {C : ℝ}, 1 ≤ C →
        ∃ T δ₀ : ℝ, 1 ≤ T ∧ 0 < δ₀ ∧
          ∀ {c : ℂ} {k : ℕ}, Renorm.InfiniteReturns c → Gap.Shielded c k B₀ →
            ∃ R : ℝ, 4 * ‖critical k c‖ ≤ R ∧ R ≤ T * ‖critical k c‖ ∧
              (∀ i ≤ k, δ₀ * R ≤ |dist (critical i c) (critical k c) - R|) ∧
              ∀ j < k, ‖critical j c‖ ≤ C * ‖critical k c‖ →
                ∃ m ≤ j, δ₀ ≤ 64 * R * ‖dyn c m‖) := by
  obtain ⟨B₀, d, ε, hB₀, _, _, hfloor⟩ :=
    infiniteReturns_guided_shielded_sweep_annulus_floor (T := 1) le_rfl
  refine ⟨B₀, hB₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hinf δ hδ
    exact (hfloor hinf δ hδ).mono (fun _ h => ⟨h.1, h.2.1⟩)
  · intro T δ₀ hT hδ₀
    exact Gap.RigidReturn.Sweep.count hB₀ hT hδ₀
  · intro T R hT hR
    exact Gap.RigidReturn.Sweep.hole hB₀ hT hR
  · intro C hC
    exact Gap.RigidReturn.Sweep.finite hB₀ hC
  · intro C hC
    obtain ⟨T, δ₀, hT, hδ₀, hdeep⟩ := Gap.RigidReturn.Sweep.deep hB₀ hC
    refine ⟨T, δ₀, hT, hδ₀, ?_⟩
    intro c k hinf hsh
    obtain ⟨R, hRlo, hRhi, hiso, hhit⟩ := hdeep hinf hsh
    refine ⟨R, hRlo, hRhi, hiso, ?_⟩
    intro j hjk hjC
    obtain ⟨m, hmj, g, v, hHit, hdep⟩ := hhit j hjk hjC
    have hnormR : ‖critical k c‖ ≤ R := by linarith [norm_nonneg (critical k c)]
    exact ⟨m, hmj, Gap.RigidReturn.Sweep.depth_floor hinf.exceptional_mem.2 hHit hnormR hδ₀ hdep⟩

/-- Original Theorem 4 (Diagnostic Collapse of `RigidReturn.NoTwelve` & Unconditional `Gap.Nested`
Lock — All 5 Open Cells):
On every `c` with `Renorm.InfiniteReturns c` and `¬Ample c`:
1. `¬Gap.RigidReturn.NoTwelve c` (Pass 155's `∃ A > 0, Landing.Supply c A` refutes `NoTwelve c`,
   so `RigidReturn.alternative` resolves to its first disjunct `Supply` and
   `RigidReturn.uniform_on_disk` is vacuously bypassed on all 5 open cells);
2. For every `A > 0, ε > 0, B : ℝ, m : ℕ, T ≥ 1`, eventually for all `n`,
   `‖dyn c (n + 1)‖ ≤ A → ε ≤ Contacts.gain c n → Gap.Shielded c n B → Gap.Nested c n m T`;
3. For every `ε > 0, T ≥ 1, η ∈ (0, 1), m : ℕ`, eventually for all `k`,
   `ε ≤ Contacts.gain c k → (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T`. -/
public theorem infiniteReturns_not_ample_not_noTwelve_and_nested_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c) :
    ¬Gap.RigidReturn.NoTwelve c ∧
    (∀ {A ε T : ℝ} (B : ℝ) (m : ℕ), 0 < A → 0 < ε → 1 ≤ T →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A → ε ≤ Contacts.gain c n →
        Gap.Shielded c n B → Gap.Nested c n m T) ∧
    (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
      ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
        (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hno
    obtain ⟨⟨A, hA, hsup, _⟩, _⟩ :=
      infiniteReturns_not_ample_factor12_synchronized_and_all_passages hinf hnotA
    exact hno ⟨A, hA, hsup⟩
  · intro A ε T B m hA hε hT
    exact Gap.nested hinf.exceptional_mem hnotA hA hε B m hT
  · intro ε T η m hε hT hη0 hη1
    by_contra hnot
    have hfreq : ∃ᶠ k : ℕ in atTop,
        ε ≤ Contacts.gain c k ∧ (∃ n L, Gap.Guided c n k L η) ∧ ¬Gap.Nested c k m T := by
      rw [Filter.not_eventually] at hnot
      exact hnot.mono (fun k hk => by push Not at hk; exact hk)
    exact hnotA (Gap.guided_coverage hinf hε hT hη0 hη1 hfreq)

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction of `volume {c | InfiniteReturns c} = 0`):
Upgrades all 5 open cells of `volume_infiniteReturns_eq_zero_iff_fivefold_synchronized_supply_signcross_cells`
with `¬Gap.RigidReturn.NoTwelve c` and the unconditional `Gap.Nested` guided-return lock. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_sweep_rotor_nested_cells :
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} = 0 ∧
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} = 0 ∧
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} = 0 ∧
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_synchronized_supply_signcross_cells]
  have h1 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A)} =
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn⟩
      obtain ⟨hno12, _, hnest⟩ := infiniteReturns_not_ample_not_noTwelve_and_nested_lock hinf hnotA
      exact ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, hno12, hnest⟩
    · rintro ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn, _, _⟩
      exact ⟨hinf, hrem, hfp, hmw, hsi, hth, hzd, hzf, hmg, hnotA, hpp, hsyn⟩
  have h2 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn⟩
      obtain ⟨hno12, _, hnest⟩ := infiniteReturns_not_ample_not_noTwelve_and_nested_lock hinf hnotA
      exact ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, hno12, hnest⟩
    · rintro ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn, _, _⟩
      exact ⟨hinf, hrem, hfp, hmic, hzd, hnotA, hpp, hsyn⟩
  have h3 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A)} =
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn⟩
      obtain ⟨hno12, _, hnest⟩ := infiniteReturns_not_ample_not_noTwelve_and_nested_lock hinf hnotA
      exact ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, hno12, hnest⟩
    · rintro ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn, _, _⟩
      exact ⟨hinf, hrem, huc, hms, hvl, hmc, hzd, hnh, hna, hnotA, hpp, hsyn⟩
  have h4 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k)} =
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr⟩
      obtain ⟨hno12, _, hnest⟩ := infiniteReturns_not_ample_not_noTwelve_and_nested_lock hinf hnotA
      exact ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest⟩
    · rintro ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, _, _⟩
      exact ⟨hinf, hh, hfp, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr⟩
  have h5 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k)} =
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
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr⟩
      obtain ⟨hno12, _, hnest⟩ := infiniteReturns_not_ample_not_noTwelve_and_nested_lock hinf hnotA
      exact ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, hno12, hnest⟩
    · rintro ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr, _, _⟩
      exact ⟨hinf, hh, huc, hms, hzd, hnotA, hsub, hnr, hne, hpp, hsyn, hclr⟩
  rw [h1, h2, h3, h4, h5]

end
end MandelbrotArea.QuadTransferKoebeSweepStrongRotorRigidBridge
