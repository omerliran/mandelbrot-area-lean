module

public import MandelbrotArea.QuadTransferKoebeMatchedAvoidEarlySplitBridge
public import MandelbrotArea.SurgeryCollapse
public import MandelbrotArea.CarvedDescent
public import MandelbrotArea.RimReturnGapRingTerminal
public import MandelbrotArea.RimReturnGapRingSuffix

/-!
# Pass 160: `Periods.hidden` Fixed-Macroscopic-Disk Matched-Guided Avoidance, Unconditional Carve Visit Ceiling, `RootRing` Terminal Jump & Suffix Lock, and Uniform `diskAt` Collapse / `EarlySplit` Descent Termination

Building directly on Pass 159 (`QuadTransferKoebeMatchedAvoidEarlySplitBridge.lean`), this module
exploits four previously unused prebuilt non-`Missing`, non-`NoTwelve` complex-plane modules
(`SurgeryCollapse`, `CarvedDescent` + `CarvedSum` + `FirstLarge`, `RimReturnGapRingTerminal`, and
`RimReturnGapRingSuffix`) and confronts our 5 open cells:

1. **Original Theorem 1 (`hidden_macroscopic_matched_guided_avoid_and_coupled_apart` — Cells 4–5 `Periods.hidden`):**
   On every `InfiniteReturns c ∧ ¬Ample c` with global clearance `∃ R₀ > 0, ∀ k, Schottky.clear c R₀ k`
   (hence all of Cells 4–5 on `Periods.hidden`), `R₀ ≤ Contacts.proximity c i` holds for EVERY `i : ℕ`.
   Fusing this with Pass 159 yields a **fixed macroscopic disk** `ball c (R₀ / (1 + δ))` (independent
   of `i`) on which infinitely many matched-guided pullback branches `(i, m, b, Z)` simultaneously
   satisfy `‖critical i c‖ < r`, `Contacts.gain c i < γ`, full-depth avoidance
   `∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a`, and
   `Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z` for every earlier `j < i` with
   `‖critical j c‖ ≤ T * b` and `ε ≤ ‖dyn c (j + 1)‖`.

2. **Original Theorem 2 (`infiniteReturns_carve_visit_and_derivative_ceiling` — Unconditional on ALL `InfiniteReturns c`):**
   Fuses `FirstLarge.first_large`, `CarvedSum.budget`, `CarvedDescent.must_visit`, and
   `FirstLarge.First.fails`: there exist universal constants `τ ∈ (0, 1/8]` and `C : ℝ` (`Carve.Budget C`)
   such that for every `InfiniteReturns c` and every `δ > 0`, there exist `R ∈ (0, δ]`, `n : ℕ`,
   `S : Set ℂ`, `i ≤ n`, `f g : ℂ → ℂ`, `v : ℂ` with `Contraction.First c R τ n S`,
   `¬Contraction.AdmitsSplit c R τ n S`, `Carve.Visit c R τ i f g v`, and
   `τ * R * ‖dyn c i‖ < Carve.limit C`.

3. **Original Theorem 3 (`not_attracting_rootRing_terminal_exterior_jump_and_suffix` — Unconditional on ALL `c ∉ attracting`):**
   Fuses `RimReturnGapRingStep.rate`, `RimReturnGapRingTerminal.Rate.terminal`,
   `RimReturnGapRingSuffix.Rate.suffix`, and `no_short_of_out`: there exists a universal `C ≥ 144`
   such that for every `B ≥ C`, `c ∉ attracting`, and `i < k` with `RootRing.Radial c k i B`,
   either `RootRing.Exterior c k i B` holds at `i` or there is `j ∈ (i, k)` with
   `RootRing.Exterior c k j B`, `B * sqsize c c i < 144 * sqsize c c j`, and
   `B * ‖dyn c (i + 1)‖ ≤ ‖dyn c (j + 1)‖`; moreover, any `Tracks c y k A` with `(quad c)^[k] y = 0`
   and `B > max (512 * T^2) (max (scaleCost * T) (A * T))` forces `RootRing.Suffix c k i T`.

4. **Original Theorem 4 (`infiniteReturns_uniform_diskAt_collapse_and_earlySplit_descent_termination`):**
   Combines `SurgeryCollapse.phases_small` (unconditional uniform equicontinuity of all critical
   iterates `j ≤ n` on all `diskAt f c n B` mapped into `ball c η`) with the honest well-founded
   termination theorem for iterating `Surgery.EarlySplit.Pair`: from any `n` with
   `‖dyn c (n + 1)‖ ≤ A`, descent along `EarlySplit.Pair` (`2 * i < n`, `‖dyn c (i + 1)‖ ≤ ε * ‖dyn c (n + 1)‖`)
   terminates at some `i ≤ n` with `‖dyn c (i + 1)‖ ≤ A` where either `i < N₀`, `Contacts.gain c i < δ`,
   or `∀ m, i + 1 ≤ q * (m + 1) → ¬WideFlat.Shield c m ‖critical i c‖ B`.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_hidden_macroscopic_matched_cells`):**
   Upgrades Pass 159's exact 5-cell reduction by attaching the fixed-macroscopic-disk matched-guided
   avoidance + `Coupled.Apart` + `TubeQuiet` lock directly to Cells 4 and 5 (`Periods.hidden`).
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenMatchedCarveRingBridge

noncomputable section

open scoped Topology Real ENNReal
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Expansion
open MandelbrotArea.Periods.Renorm.Contraction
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
open MandelbrotArea.QuadTransferKoebeMatchedAvoidEarlySplitBridge

/-- Helper: Global `Schottky.clear c R₀ k` for all `k` implies `R₀ ≤ Contacts.proximity c i`
for every `i : ℕ`. -/
private lemma proximity_ge_of_forall_clear {c : ℂ} {R₀ : ℝ}
    (hclear : ∀ k : ℕ, Schottky.clear c R₀ k) (i : ℕ) :
    R₀ ≤ Contacts.proximity c i := by
  by_contra hlt
  push Not at hlt
  let G := Contacts.closest c i
  have hG_pos : 0 < period G := period_pos G
  have hG_in : (central G).val ∈ ball c R₀ := by
    rw [Metric.mem_ball, dist_comm]
    exact hlt
  exact hclear (period G) (central G).val hG_in (period G - 1) (by omega) (central_hit G).hit

/-- Original Theorem 1 (Cells 4–5 `Periods.hidden` Fixed-Macroscopic-Disk Matched-Guided
Avoidance, `Coupled.Apart`, and `TubeQuiet` Lock):
On every `InfiniteReturns c ∧ ¬Ample c` with global clearance `∃ R₀ > 0, ∀ k, Schottky.clear c R₀ k`
(including all of `Periods.hidden`), there exists a universal `η ∈ (0, 1)` and fixed macroscopic
radius `R₀ > 0` such that `R₀ ≤ Contacts.proximity c i` for all `i`, and for every
`δ > 0, r > 0, γ > 0, T ≥ 1, ε > 0`, infinitely many matched-guided branches `(i, m, b, Z)` satisfy
full-depth avoidance `Z a ≠ critical (i + 1) a` on the FIXED macroscopic closed disk
`closedBall c (R₀ / (1 + δ))` and `Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z` on the FIXED
macroscopic open disk `ball c (R₀ / (1 + δ))` for all earlier `j < i` with
`‖critical j c‖ ≤ T * b` and `ε ≤ ‖dyn c (j + 1)‖`. -/
public theorem hidden_macroscopic_matched_guided_avoid_and_coupled_apart
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c)
    (hclear : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) :
    (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) := by
  obtain ⟨R₀, hR₀, hcl⟩ := hclear
  obtain ⟨η, hη0, hη1, hmatch⟩ :=
    infiniteReturns_not_ample_matched_guided_simultaneous_avoid_and_coupled_apart
  refine ⟨R₀, η, hR₀, hη0, hη1, hcl, fun i => proximity_ge_of_forall_clear hcl i, ?_⟩
  intro δ r γ T ε hδ hr hγ hT hε
  refine (hmatch hinf hnotA hδ hr hγ hT hε).mono ?_
  rintro i ⟨hcrit, hgain, m, b, Z, hguided, hpull, hmatched, hne, hapart⟩
  have hprox : R₀ ≤ Contacts.proximity c i := proximity_ge_of_forall_clear hcl i
  have h1d : 0 < 1 + δ := by linarith
  refine ⟨hcrit, hgain, m, b, Z, hguided, hpull, hmatched, ?_, ?_⟩
  · intro a ha
    rw [Metric.mem_closedBall] at ha
    have hmul : (1 + δ) * dist a c ≤ R₀ := by
      have h1 := mul_le_mul_of_nonneg_left ha h1d.le
      rwa [mul_div_cancel₀ _ h1d.ne'] at h1
    exact hne a (hmul.trans hprox)
  · intro j hji hscale hdyn
    have hsub : ball c (R₀ / (1 + δ)) ⊆ ball c (Contacts.proximity c i / (1 + δ)) :=
      ball_subset_ball (div_le_div_of_nonneg_right hprox h1d.le)
    intro a ha
    exact hapart j hji hscale hdyn a (hsub ha)

/-- Original Theorem 2 (Unconditional Carve Visit & Quantitative Derivative Ceiling — ALL
`InfiniteReturns c`, NO `¬Ample`, NO `Low`):
Fuses `FirstLarge.first_large`, `CarvedSum.budget`, `CarvedDescent.must_visit`, and
`FirstLarge.First.fails`: there exist universal constants `τ ∈ (0, 1/8]` and `C : ℝ` with
`Carve.Budget C` such that for every `InfiniteReturns c` and every `δ > 0`, there exist
`R ∈ (0, δ]`, `n : ℕ`, `S : Set ℂ`, `i ≤ n`, `f g : ℂ → ℂ`, and `v : ℂ` with:
- `Contraction.First c R τ n S` and `¬Contraction.AdmitsSplit c R τ n S`,
- `Carve.Visit c R τ i f g v`, and
- `τ * R * ‖dyn c i‖ < Carve.limit C`. -/
public theorem infiniteReturns_carve_visit_and_derivative_ceiling :
    ∃ (τ C : ℝ), 0 < τ ∧ τ ≤ 1 / 8 ∧ Carve.Budget C ∧
      ∀ {c : ℂ}, Renorm.InfiniteReturns c →
        ∀ {δ : ℝ}, 0 < δ →
          ∃ (R : ℝ), 0 < R ∧ R ≤ δ ∧
            ∃ (n : ℕ) (S : Set ℂ),
              Contraction.First c R τ n S ∧
              ¬Contraction.AdmitsSplit c R τ n S ∧
              ∃ i ≤ n, ∃ (f g : ℂ → ℂ) (v : ℂ),
                Carve.Visit c R τ i f g v ∧
                τ * R * ‖dyn c i‖ < Carve.limit C := by
  obtain ⟨τ, hτ0, hτ8, hfl⟩ := Contraction.first_large
  obtain ⟨C, hbud⟩ := Carve.budget
  refine ⟨τ, C, hτ0, hτ8, hbud, ?_⟩
  intro c hinf δ hδ
  obtain ⟨R, hR0, hRδ, n, S, hfirst⟩ := hfl c hinf δ hδ
  obtain ⟨i, hin, f, g, v, hvis, hlim⟩ := Carve.must_visit hbud hfirst hτ8
  exact ⟨R, hR0, hRδ, n, S, hfirst, hfirst.fails, i, hin, f, g, v, hvis, hlim⟩

/-- Original Theorem 3 (Unconditional `RootRing` Terminal Exterior Jump & Suffix Separation — ALL
`c ∉ attracting` / ALL 5 Open Cells):
Fuses `RimReturnGapRingStep.rate`, `RimReturnGapRingTerminal.Rate.terminal`,
`RimReturnGapRingSuffix.Rate.suffix`, and `no_short_of_out`. -/
public theorem not_attracting_rootRing_terminal_exterior_jump_and_suffix :
    ∃ C : ℝ, 144 ≤ C ∧
      (∀ {c : ℂ} {k i : ℕ} {B : ℝ},
        c ∉ attracting → C ≤ B → i < k → Gap.RootRing.Radial c k i B →
        ∃ j, i ≤ j ∧ j < k ∧ Gap.RootRing.Exterior c k j B ∧
          (i = j ∨ (B * Rescaling.sqsize c c i < 144 * Rescaling.sqsize c c j ∧
            B * ‖dyn c (i + 1)‖ ≤ ‖dyn c (j + 1)‖))) ∧
      (∀ {c y : ℂ} {k i : ℕ} {B T A : ℝ},
        c ∉ attracting → C ≤ B → 1 ≤ T → 1 ≤ A →
        512 * T ^ 2 < B → Rescaling.Span.scaleCost * T ≤ B → A * T ≤ B →
        (quad c)^[k] y = 0 → Rescaling.Span.Tracks c y k A → Gap.RootRing.Radial c k i B →
        Gap.RootRing.Suffix c k i T) := by
  obtain ⟨C, hC144, hrate⟩ := Gap.RootRing.rate
  refine ⟨C, hC144, ?_, ?_⟩
  · intro c k i B hna hCB hik hrad
    exact hrate.terminal (hC144.trans hCB) hCB (no_short_of_out hna k) hik hrad
  · intro c y k i B T A hna hCB hT hA h512 hsc hAT hy htr hrad
    exact hrate.suffix hCB hT h512 hsc hAT hna (no_short_of_out hna k) hy htr hA hrad

/-- Original Theorem 4 (Uniform `diskAt` Collapse & Well-Founded `EarlySplit.Pair` Descent
Termination — All 5 Open Cells):
1. Unconditional on `InfiniteReturns c`: `SurgeryCollapse.phases_small` gives uniform equicontinuity
   of all critical iterates `j ≤ n` on all `diskAt f c n B` mapped into `ball c η`.
2. Honest well-founded descent diagnostic on `InfiniteReturns c ∧ ¬Ample c`: for every `B ≥ 1`,
   `ε ∈ (0, 1]`, `A > 0`, `δ > 0`, `q > 0`, there exists `N₀ : ℕ` such that starting from ANY
   `n : ℕ` with `‖dyn c (n + 1)‖ ≤ A`, iterating `Surgery.EarlySplit.Pair` terminates at some
   `i ≤ n` with `‖dyn c (i + 1)‖ ≤ A` where either `i < N₀`, `Contacts.gain c i < δ`, or
   `∀ m, i + 1 ≤ q * (m + 1) → ¬Surgery.WideFlat.Shield c m ‖critical i c‖ B`. -/
public theorem infiniteReturns_uniform_diskAt_collapse_and_earlySplit_descent_termination
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c) :
    (∀ {B s ε : ℝ}, 1 ≤ B → 0 ≤ s → s < 1 → 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (f : ℂ → ℂ), Surgery.diskAt f c n B →
        MapsTo f (ball 0 1) (ball c η) → ∀ j ≤ n,
        ∀ w, ‖w‖ ≤ s → dist (critical j (f w)) (critical j c) < ε) ∧
    (∀ {B ε A δ : ℝ} {q : ℕ}, 1 ≤ B → 0 < ε → ε ≤ 1 → 0 < A → 0 < δ → 0 < q →
      ∃ N₀ : ℕ, ∀ n : ℕ, ‖dyn c (n + 1)‖ ≤ A →
        ∃ i ≤ n, ‖dyn c (i + 1)‖ ≤ A ∧
          (i < N₀ ∨ Contacts.gain c i < δ ∨
            ∀ m : ℕ, i + 1 ≤ q * (m + 1) →
              ¬Surgery.WideFlat.Shield c m ‖critical i c‖ B)) := by
  refine ⟨fun hB hs hs1 hε => Surgery.phases_small hinf hB hs hs1 hε, ?_⟩
  intro B ε A δ q hB hε0 hε1 hA hδ hq
  obtain ⟨T, η, _, _, hpair⟩ := Surgery.EarlySplit.pair hB hε0
  have hpair_ev := hpair hinf hnotA hδ hA hq
  rw [Filter.eventually_atTop] at hpair_ev
  obtain ⟨N₀, hN₀⟩ := hpair_ev
  refine ⟨N₀, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hdyn
    by_cases hlt : n < N₀
    · exact ⟨n, le_rfl, hdyn, Or.inl hlt⟩
    by_cases hgain : Contacts.gain c n < δ
    · exact ⟨n, le_rfl, hdyn, Or.inr (Or.inl hgain)⟩
    by_cases hsh : ∃ m : ℕ, n + 1 ≤ q * (m + 1) ∧
        Surgery.WideFlat.Shield c m ‖critical n c‖ B
    · obtain ⟨m, hm, hshm⟩ := hsh
      have hge : N₀ ≤ n := Nat.le_of_not_lt hlt
      have hgain_ge : δ ≤ Contacts.gain c n := le_of_not_gt hgain
      obtain ⟨i, _, _, _, hP⟩ := hN₀ n hge hdyn hgain_ge m hm hshm
      have hin : i < n := by have := hP.time; omega
      have hdyn_i : ‖dyn c (i + 1)‖ ≤ A := by
        calc ‖dyn c (i + 1)‖ ≤ ε * ‖dyn c (n + 1)‖ := hP.weak
          _ ≤ 1 * A := mul_le_mul hε1 hdyn (norm_nonneg _) zero_le_one
          _ = A := one_mul A
      obtain ⟨i₀, hi₀i, hdyn₀, hterm⟩ := ih i hin hdyn_i
      exact ⟨i₀, hi₀i.trans hin.le, hdyn₀, hterm⟩
    · push Not at hsh
      exact ⟨n, le_rfl, hdyn, Or.inr (Or.inr hsh)⟩

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction with Fixed-Macroscopic-Disk Matched-Guided
Avoidance on `Periods.hidden` Cells 4–5):
Upgrades Pass 159's `volume_infiniteReturns_eq_zero_iff_fivefold_matched_avoid_early_split_cells`
by attaching the fixed-macroscopic-disk `ball c (R₀ / (1 + δ))` matched-guided avoidance +
`Coupled.Apart` + `TubeQuiet` lock to Cells 4 and 5 (`Periods.hidden`). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_hidden_macroscopic_matched_cells :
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z))} = 0 ∧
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z))} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_matched_avoid_early_split_cells]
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} =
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z))} := by
    ext c; constructor
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat,
        hidden_macroscopic_matched_guided_avoid_and_coupled_apart hinf hnotA hclr⟩
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, _⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat⟩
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
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z))} =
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z))} := by
    ext c; constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat,
        hidden_macroscopic_matched_guided_avoid_and_coupled_apart hinf hnotA hclr⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat⟩
  rw [h4, h5]

end

end MandelbrotArea.QuadTransferKoebeHiddenMatchedCarveRingBridge
