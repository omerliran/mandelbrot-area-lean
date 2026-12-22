module

public import MandelbrotArea.QuadTransferKoebePersistentPairsAreaReachBridge
public import MandelbrotArea.LandingFailure
public import MandelbrotArea.RimReturnGapExtendSupply
public import MandelbrotArea.RimReturnGapSamples
public import MandelbrotArea.RimReturnGapSweepShielded
public import MandelbrotArea.RimReturnGapSignCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 155: Unconditional Factor-12 `Landing.Synchronized` Upgrade, Universal Guided-Shielded
# Annulus Derivative Floor, and Automatic `SignCross.descent` on `Periods.hidden` & Cell 1

1. **Unconditional Factor-12 `Landing.Synchronized` & `all_passages` Lock (All 5 Open Cells):**
   Combines `RimReturnGapExtendSupply.supply` (`∃ A > 0, Supply c A`) with
   `LandingFailure.Supply.synchronized` to upgrade Pass 154's `PersistentPairs c` unconditionally
   to sharp factor-12 `Landing.Synchronized c A` (`∀ N δ ε, ∃ n z, ‖z‖ < δ ∧ Slow c z n A 12 ∧ Both c z n N ε`),
   and packages `LandingFailure.all_passages` across all 5 open cells.

2. **Universal Guided-Shielded Sweep Annulus Derivative Floor (Unconditional — NO `¬Ample`,
   NO `Visits.Low`, All 5 Open Cells):**
   Combines `RimReturnGapSamples.guided_samples`, `RimReturnGapFence.Guided.shielded`, and
   `RimReturnGapSweepShielded.shielded` to obtain universal constants `B₀ ≥ 1, d > 0, ε > 0`
   such that every `InfiniteReturns c` has infinitely many arbitrarily small `Shielded c k B₀`
   returns carrying an annulus `z ∈ Icc (T + d) (2 * T)` with uniform derivative floor
   `ε ≤ ‖critical k c‖ * ‖dyn c j‖` for all `j ≤ k` landing in the annulus.

3. **`Periods.hidden` Automatic `R₀`-Disk `SignCross.descent` & `¬Apart` Lock (Cells 4 & 5):**
   Uses `ball c R₀ ⊆ Periods.hidden` to discharge `Schottky.clear c R₀ k` automatically for all `k`,
   firing `RimReturnGapSignCoverage.SignCross.descent` directly at `R = R₀` without any `clear`
   hypothesis.

4. **Cell 1 `StrictInteriorMacroscopicWindowPeer` Window `SignCross.descent` Lock:**
   Discharges `Schottky.clear c (4 * r m) (period (U m) - 1)` at every active strict-interior scale,
   firing `SignCross.descent` automatically at `R = 4 * r m, k = period (U m) - 1`.

5. **Upgraded Exact 5-Cell Reduction:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_persistentPairs_area_reach_cells` to
   `volume_infiniteReturns_eq_zero_iff_fivefold_synchronized_supply_signcross_cells`.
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

namespace MandelbrotArea.QuadTransferKoebeSynchronizedSupplySignCrossBridge
noncomputable section

/-- Original Theorem 1 (Unconditional Factor-12 `Landing.Synchronized` Upgrade & `all_passages`
Lock — All 5 Open Cells):
On every `c` with `Renorm.InfiniteReturns c` and `¬Ample c`:
1. `∃ A : ℝ, 0 < A ∧ Landing.Supply c A ∧ Landing.Synchronized c A` (exact factor-12 `Slow c z n A 12 ∧ Both c z n N ε`
   arbitrarily close to 0 for all `N, ε`);
2. For all `A > 0, N : ℕ, ε > 0`, there exists `r > 0` such that every passage
   `Previous c k q (2 * size c q)` with `size c q < r` either has `A * ‖dyn c k‖ < ‖dyn c q‖`
   or produces an explicit factor-12 `Slow c z (q - k) (24 * 10^60 * A) 12 ∧ Both c z (q - k) N ε`
   witness with `‖z‖ ≤ 6 * 10^60 * size c q`. -/
public theorem infiniteReturns_not_ample_factor12_synchronized_and_all_passages
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c) :
    (∃ A : ℝ, 0 < A ∧ Landing.Supply c A ∧ Landing.Synchronized c A) ∧
    (∀ {A ε : ℝ} (N : ℕ), 0 < A → 0 < ε →
      ∃ r : ℝ, 0 < r ∧ ∀ {k q : ℕ}, Previous c k q (2 * size c q) → size c q < r →
        A * ‖dyn c k‖ < ‖dyn c q‖ ∨
        ∃ z : ℂ, ‖z‖ ≤ 6 * 10 ^ 60 * size c q ∧
          Slow c z (q - k) (24 * 10 ^ 60 * A) 12 ∧ Both c z (q - k) N ε) := by
  obtain ⟨A, hA, hsup⟩ := Gap.RigidReturn.Extension.supply hinf
  exact ⟨⟨A, hA, hsup, hsup.synchronized hinf hnotA hA⟩,
    fun N hA' hε => Landing.all_passages hinf hnotA hA' N hε⟩

/-- Original Theorem 2 (Universal Guided-Shielded Sweep Annulus Derivative Floor — Unconditional,
NO `¬Ample`, NO `Visits.Low`, All 5 Open Cells):
For every `T ≥ 1`, there exist universal constants `B₀ ≥ 1, d > 0, ε > 0` such that on every
`c` with `Renorm.InfiniteReturns c` and every `δ > 0`, infinitely many returns `k` satisfy
`‖critical k c‖ < δ`, `Gap.Shielded c k B₀`, and carry an annulus `z ∈ Icc (T + d) (2 * T)`
on which every earlier iterate `j ≤ k` with
`(z - d) * ‖critical k c‖ < dist (critical j c) (critical k c) ≤ z * ‖critical k c‖`
obeys the uniform derivative floor `ε ≤ ‖critical k c‖ * ‖dyn c j‖`. -/
public theorem infiniteReturns_guided_shielded_sweep_annulus_floor
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ B₀ d ε : ℝ, 1 ≤ B₀ ∧ 0 < d ∧ 0 < ε ∧
      ∀ {c : ℂ}, Renorm.InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
        ∃ᶠ k : ℕ in atTop,
          ‖critical k c‖ < δ ∧
          Gap.Shielded c k B₀ ∧
          ∃ z ∈ Set.Icc (T + d) (2 * T), ∀ j ≤ k,
            (z - d) * ‖critical k c‖ < dist (critical j c) (critical k c) →
            dist (critical j c) (critical k c) ≤ z * ‖critical k c‖ →
              ε ≤ ‖critical k c‖ * ‖dyn c j‖ := by
  obtain ⟨A, η, _hA, hη0, hη1, hsamp⟩ := Gap.guided_samples
  let B₀ : ℝ := 4 * stretch (1 - η) ^ 2
  have hst1 : 1 ≤ stretch (1 - η) := by
    have h := stretch_mono le_rfl (sub_nonneg.mpr hη1.le) (by linarith)
    rwa [stretch_zero] at h
  have hB₀ : 1 ≤ B₀ := by
    have hsq : 1 ≤ stretch (1 - η) ^ 2 := one_le_pow₀ hst1
    unfold B₀
    linarith
  obtain ⟨d, ε, hd, hε, hsw⟩ := Gap.RigidReturn.Sweep.shielded hB₀ hT
  refine ⟨B₀, d, ε, hB₀, hd, hε, fun {c} hinf δ hδ => ?_⟩
  refine (hsamp c hinf δ hδ).mono ?_
  rintro k ⟨hkδ, n, L, _hlow, hG⟩
  have hsh : Gap.Shielded c k B₀ := hG.shielded
  exact ⟨hkδ, hsh, hsw hinf hsh⟩

/-- Original Theorem 3 (`Periods.hidden` Automatic `R₀`-Disk `SignCross.descent` & `¬Apart`
Lock — Cells 4 & 5):
On every `c ∈ Periods.hidden` with `¬Ample c`, there exists `R₀ > 0` such that
`Schottky.clear c R₀ k` holds for ALL `k : ℕ`, and consequently `SignCross.descent` fires
automatically at `R = R₀` without any `clear` hypothesis: for all `A ≥ 1, δ > 0`, eventually
for all `k`, any `Guided c n k L η`, `Mark c (Y c) k L A`, `Pull c R₀ k Y`,
`(1 + δ) * dist a c ≤ R₀`, `i < k`, and `critical (i + 1) a = (quad a)^[i + 1] (Y a)`
forces `∃ x ∈ ball c R₀, critical i x = (quad x)^[i] (Y x)` (so `¬Apart c R₀ i Y`). -/
public theorem hidden_signCross_automatic_descent_and_no_apart
    {c : ℂ} (hh : c ∈ Periods.hidden) (hnotA : ¬Ample c) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ (∀ k : ℕ, Schottky.clear c R₀ k) ∧
      ∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
        ∀ᶠ k : ℕ in atTop, ∀ {n i : ℕ} {L η : ℝ} {Y : ℂ → ℂ} {a : ℂ},
          Gap.Guided c n k L η → Gap.SignCross.Mark c (Y c) k L A →
          Schottky.Pull c R₀ k Y → (1 + δ) * dist a c ≤ R₀ → i < k →
          critical (i + 1) a = (quad a)^[i + 1] (Y a) →
          ∃ x ∈ ball c R₀, critical i x = (quad x)^[i] (Y x) := by
  have hna : c ∉ attracting := by
    rw [Periods.hidden_eq] at hh
    exact (interior_subset hh).2
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp Periods.hidden_open c hh
  have hclear : ∀ k : ℕ, Schottky.clear c R₀ k := by
    intro k t ht i _hi hhit
    have hth : t ∈ Periods.hidden := hball ht
    rw [Periods.hidden_eq] at hth
    have hta : t ∉ attracting := (interior_subset hth).2
    exact LocalSize.no_zero hta i hhit
  refine ⟨R₀, hR₀, hclear, fun {A δ} hA hδ => ?_⟩
  filter_upwards [Gap.SignCross.descent hna hnotA hA hδ] with k hk n i L η Y a hG hM hP ha hi hEq
  exact hk hG hM (hclear k) hP hR₀ ha hi hEq

/-- Original Theorem 4 (Cell 1 `StrictInteriorMacroscopicWindowPeer` Window `SignCross.descent`
Lock):
Along any strict-interior witnessing sequence `(ε, U, r)`, `Schottky.clear c (4 * r m) (period (U m) - 1)`
holds at every active scale, so `SignCross.descent` fires automatically at `R = 4 * r m` and
`k = period (U m) - 1` without any extra `clear` hypothesis. -/
public theorem strictInterior_signCross_window_descent_lock
    {c : ℂ} (hc : c ∉ attracting) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
      0 < ε ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto (fun m => period (U m)) atTop atTop ∧
      (∃ᶠ m in atTop, 0 < r m ∧ dist c (central (U m)).val ≤ (4 / (1 + ε)) * r m) ∧
      ∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
        ∀ᶠ m in atTop, 0 < r m → dist c (central (U m)).val ≤ (4 / (1 + ε)) * r m →
          ∀ {n i : ℕ} {L η : ℝ} {Y : ℂ → ℂ} {a : ℂ},
            Gap.Guided c n (period (U m) - 1) L η →
            Gap.SignCross.Mark c (Y c) (period (U m) - 1) L A →
            Schottky.Pull c (4 * r m) (period (U m) - 1) Y →
            (1 + δ) * dist a c ≤ 4 * r m → i < period (U m) - 1 →
            critical (i + 1) a = (quad a)^[i + 1] (Y a) →
            ∃ x ∈ ball c (4 * r m), critical i x = (quad x)^[i] (Y x) := by
  rcases hsi with ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩
  have hper_sub : Tendsto (fun m => period (U m) - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hper ⊢
    intro N
    obtain ⟨K, hK⟩ := hper (N + 1)
    exact ⟨K, fun m hm => by have := hK m hm; omega⟩
  refine ⟨ε, U, r, hε, hr0, hper, hfreq, fun {A δ} hA hδ => ?_⟩
  filter_upwards [hwin, hper_sub.eventually (Gap.SignCross.descent hc hnotA hA hδ)]
    with m hwm hdesc hrm hdist n i L η Y a hG hM hP ha hi hEq
  have hclear : Schottky.clear c (4 * r m) (period (U m) - 1) := by
    intro t ht j hj
    have ht_in : t ∈ ball (central (U m)).val (8 * r m) := by
      rw [Metric.mem_ball] at ht ⊢
      have htri := dist_triangle t c (central (U m)).val
      have hlt1 : 4 / (1 + ε) < 4 := by
        rw [div_lt_iff₀ (by linarith : 0 < 1 + ε)]
        linarith
      have h4lt : dist c (central (U m)).val < 4 * r m :=
        hdist.trans_lt (mul_lt_mul_of_pos_right hlt1 hrm)
      linarith
    exact hwm.free t ht_in j hj
  exact hdesc hG hM hclear hP (by positivity) ha hi hEq

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction of `volume {c | InfiniteReturns c} = 0`):
Upgrades all 5 open cells of `volume_infiniteReturns_eq_zero_iff_fivefold_persistentPairs_area_reach_cells`
with unconditional factor-12 `∃ A > 0, Landing.Synchronized c A`, and adds the automatic `R₀`-disk
`SignCross.descent` lock on Cells 4–5 (`Periods.hidden`). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_synchronized_supply_signcross_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k)} = 0 := by
  have hbase := volume_infiniteReturns_eq_zero_iff_fivefold_persistentPairs_area_reach_cells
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
      rcases hc with ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, hpp, _⟩
      obtain ⟨A, hA, _, hsync⟩ := (infiniteReturns_not_ample_factor12_synchronized_and_all_passages hinf hnotA).1
      exact ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, hpp, ⟨A, hA, hsync⟩⟩
    · refine measure_mono_null (fun c hc => ?_) h2
      rcases hc with ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, _⟩
      obtain ⟨A, hA, _, hsync⟩ := (infiniteReturns_not_ample_factor12_synchronized_and_all_passages hinf hnotA).1
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hpp, ⟨A, hA, hsync⟩⟩
    · refine measure_mono_null (fun c hc => ?_) h3
      rcases hc with ⟨hinf, hrem, huc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA, hpp, _⟩
      obtain ⟨A, hA, _, hsync⟩ := (infiniteReturns_not_ample_factor12_synchronized_and_all_passages hinf hnotA).1
      exact ⟨hinf, hrem, huc, hmse, hvl2, hmsc, hzd, hnph, hnpm, hnotA, hpp, ⟨A, hA, hsync⟩⟩
    · refine measure_mono_null (fun c hc => ?_) h4
      rcases hc with ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnnr, hnexp, hpp, _⟩
      obtain ⟨A, hA, _, hsync⟩ := (infiniteReturns_not_ample_factor12_synchronized_and_all_passages hinf hnotA).1
      obtain ⟨R₀, hR₀, hcl, _⟩ := hidden_signCross_automatic_descent_and_no_apart hhid hnotA
      exact ⟨hinf, hhid, hpeer, hmic, hzd, hnotA, hsub, hnnr, hnexp, hpp, ⟨A, hA, hsync⟩, ⟨R₀, hR₀, hcl⟩⟩
    · refine measure_mono_null (fun c hc => ?_) h5
      rcases hc with ⟨hinf, hhid, huc, hmse, hzd, hnotA, hsub, hnnr, hnexp, hpp, _⟩
      obtain ⟨A, hA, _, hsync⟩ := (infiniteReturns_not_ample_factor12_synchronized_and_all_passages hinf hnotA).1
      obtain ⟨R₀, hR₀, hcl, _⟩ := hidden_signCross_automatic_descent_and_no_apart hhid hnotA
      exact ⟨hinf, hhid, huc, hmse, hzd, hnotA, hsub, hnnr, hnexp, hpp, ⟨A, hA, hsync⟩, ⟨R₀, hR₀, hcl⟩⟩

end
end MandelbrotArea.QuadTransferKoebeSynchronizedSupplySignCrossBridge
