module

public import MandelbrotArea.QuadTransferKoebeHiddenMatchedCarveRingBridge
public import MandelbrotArea.SurgeryCircuitCoverage
public import MandelbrotArea.ContactEscape
public import MandelbrotArea.RescaleSignedAvoid

/-!
# Pass 161: `Periods.hidden` Uniform Normal-Family Cauchy/Lipschitz Lock, `SurgeryCircuitCoverage` Radial Obstruction, `ContactEscape` Sphere Blowup, and `RescaleSignedAvoid` Precritical Localization

Building directly on Pass 160 (`QuadTransferKoebeHiddenMatchedCarveRingBridge.lean`), this module
pushes our fixed-macroscopic-disk matched-guided family `{Z_k}` on `Periods.hidden` (Cells 4–5)
to uniform Cauchy derivative and Lipschitz equicontinuity bounds, and bridges three additional
untouched prebuilt non-`Missing`, non-`NoTwelve` complex-plane modules (`SurgeryCircuitCoverage`,
`ContactEscape`, and `RescaleSignedAvoid`):

1. **Original Theorem 1 (`hidden_macroscopic_pull_normal_family_cauchy_lipschitz_lock` — Cells 4–5 `Periods.hidden`):**
   Proves the universal precritical escape-radius bound `(quad t)^[n] z = 0 → ‖z‖ ≤ max 2 ‖t‖`,
   and uses it on the fixed macroscopic disk `ball c R₀` of `Periods.hidden` to upgrade every
   matched-guided pullback branch `Z` from Pass 160 with:
   - uniform sup bound `∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)`,
   - uniform Cauchy derivative bound `∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀`,
   - uniform Lipschitz equicontinuity on `closedBall c (R₀ / 2)`,
   - quadratic convergence at the center `dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2`,
   - uniform derivative floor `η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖`.

2. **Original Theorem 2 (`not_ample_circuit_radial_obstruction` — All 5 Open Cells):**
   From `SurgeryCircuitCoverage.radial_obstruction`: on every `c ∉ attracting` with `¬Ample c`,
   eventually at every `Low c C n` with `Circuit.mass n (Barrier.roots c n B) ≤ m`,
   `B ≤ (12 * Circuit.scale m n) ^ m * ‖dyn c n‖`.

3. **Original Theorem 3 (`not_attracting_contact_escape_sphere_blowup` — Unconditional on ALL `c ∉ attracting`):**
   From `ContactEscape.exterior_near` and `ContactEscape.too_far`: for every component `H` and
   `B ≥ 1`, there is `z ∉ M` inside `ball c (dist c (central H).val)`, and eventually for every
   `R ≥ dist c (central H).val`, `∃ z ∈ sphere c R, B ^ n < ‖dyn z n‖`.

4. **Original Theorem 4 (`not_attracting_signed_avoid_precritical_localization` — Unconditional on ALL `c ∉ attracting`):**
   From `RescaleSignedAvoid`: under `Signed.Avoid c ξ j d`, any precritical root `(quad c)^[j + 1] z = 0`
   with `ξ * z ^ 2 = 1` satisfies `d * ‖ξ - zeroSite c j‖ ≤ 2 * energy c j` and
   `∀ i < j, d / 2 ≤ ‖slope c ξ i + ReturnJet.Reciprocal.coeff c i‖`.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_hidden_normal_family_cells`):**
   Upgrades Cells 4–5 (`Periods.hidden`) in Pass 160's exact 5-cell equivalence with the uniform
   normal-family Cauchy/Lipschitz + quadratic center convergence + derivative floor lock.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenNormalFamilyCircuitBridge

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
open MandelbrotArea.QuadTransferKoebeMatchedAvoidEarlySplitBridge
open MandelbrotArea.QuadTransferKoebeHiddenMatchedCarveRingBridge

/-- Universal escape-radius bound on any precritical root:
if `(quad t)^[n] z = 0`, then `‖z‖ ≤ max 2 ‖t‖`. -/
public lemma precritical_root_norm_le_max_two_norm {t z : ℂ} {n : ℕ}
    (h : (quad t)^[n] z = 0) : ‖z‖ ≤ max 2 ‖t‖ := by
  by_contra hgt
  push Not at hgt
  have h2 : 2 < ‖z‖ := (le_max_left 2 ‖t‖).trans_lt hgt
  have ht : ‖t‖ < ‖z‖ := (le_max_right 2 ‖t‖).trans_lt hgt
  have hgrow : ∀ k : ℕ, ‖z‖ ≤ ‖(quad t)^[k] z‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set w := (quad t)^[k] z
      have hw2 : 2 < ‖w‖ := h2.trans_le ih
      have hwt : ‖t‖ < ‖w‖ := ht.trans_le ih
      have hstep : ‖w‖ ^ 2 - ‖t‖ ≤ ‖quad t w‖ := by
        have h1 : ‖w ^ 2‖ - ‖t‖ ≤ ‖w ^ 2 + t‖ := by
          have := norm_sub_norm_le (w ^ 2) (-t)
          simpa [sub_neg_eq_add, norm_neg] using this
        simpa [quad, norm_pow] using h1
      have hsq : 2 * ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith
      linarith
  have hpos : 0 < ‖z‖ := by linarith
  have h0 := hgrow n
  rw [h, norm_zero] at h0
  linarith

/-- Original Theorem 1 (Cells 4–5 `Periods.hidden` Uniform Normal-Family Cauchy Derivative,
Lipschitz Equicontinuity, Quadratic Center Convergence, and Derivative Floor Lock):
Upgrades Pass 160's fixed-macroscopic-disk matched-guided family `{Z_k}` on `Periods.hidden`
with uniform sup bound `max 2 (‖c‖ + R₀)` on `ball c R₀`, uniform Cauchy derivative bound and
Lipschitz constant `2 * max 2 (‖c‖ + R₀) / R₀` on `closedBall c (R₀ / 2)`, quadratic convergence
`dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2`, and uniform derivative floor
`η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖`. -/
public theorem hidden_macroscopic_pull_normal_family_cauchy_lipschitz_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c)
    (hclear : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) :
    (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) := by
  obtain ⟨R₀, η, hR₀, hη0, hη1, hcl, hprox_ge, hfreq⟩ :=
    hidden_macroscopic_matched_guided_avoid_and_coupled_apart hinf hnotA hclear
  refine ⟨R₀, η, hR₀, hη0, hη1, hcl, hprox_ge, ?_⟩
  intro δ r γ T ε hδ hr hγ hT hε
  refine (hfreq hδ hr hγ hT hε).mono ?_
  rintro i ⟨hcrit, hgain, m, b, Z, hguided, hpull, hmatched, hne, hapart⟩
  have hdyn_floor : η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ := by
    have := hguided.lower
    linarith
  have hb_le : b ≤ ‖critical i c‖ := hguided.earlier i le_rfl
  have hZc_dist : dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 := by
    have hcoeff : 0 ≤ 9 * (1 / η ^ 3) + 16 := by positivity
    have hsq : b ^ 2 ≤ ‖critical i c‖ ^ 2 :=
      pow_le_pow_left₀ hguided.pos.le hb_le 2
    exact hmatched.close.trans (mul_le_mul_of_nonneg_left hsq hcoeff)
  have hsub_ball : ball c R₀ ⊆ ball c (Contacts.proximity c i) :=
    ball_subset_ball (hprox_ge i)
  have hZ_ana : AnalyticOnNhd ℂ Z (ball c R₀) := hpull.ana.mono hsub_ball
  have hZ_bd : ∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀) := by
    intro t ht
    have hends : (quad t)^[i] (Z t) = 0 := hpull.ends t (hsub_ball ht)
    have hmax := precritical_root_norm_le_max_two_norm hends
    have ht_le : ‖t‖ ≤ ‖c‖ + R₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at ht
      have := norm_sub_norm_le t c
      linarith
    exact hmax.trans (max_le_max_left 2 ht_le)
  have hZ_deriv : ∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀ := by
    intro t ht
    have hM0 : 0 ≤ max 2 (‖c‖ + R₀) := le_trans (by norm_num) (le_max_left 2 _)
    have hrad : ∀ ρ : ℝ, 0 < ρ → ρ < R₀ / 2 → ‖deriv Z t‖ ≤ max 2 (‖c‖ + R₀) / ρ := by
      intro ρ hρ0 hρlt
      have hcb_sub : closedBall t ρ ⊆ ball c R₀ := by
        intro w hw
        rw [Metric.mem_closedBall] at hw ht
        rw [Metric.mem_ball]
        linarith [dist_triangle w t c]

      have hdiff' : DiffContOnCl ℂ Z (ball t ρ) := by
        refine ⟨(hZ_ana.mono (ball_subset_closedBall.trans hcb_sub)).differentiableOn, ?_⟩
        rw [closure_ball t hρ0.ne']
        exact (hZ_ana.mono hcb_sub).continuousOn
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hdiff'
        (fun w hw => hZ_bd w (hcb_sub (sphere_subset_closedBall hw)))
    by_contra hgt
    push Not at hgt
    have hpos_d : 0 < ‖deriv Z t‖ := lt_of_le_of_lt (by positivity) hgt
    have hlt_r : max 2 (‖c‖ + R₀) / ‖deriv Z t‖ < R₀ / 2 := by
      rw [div_lt_iff₀ hpos_d]
      have h1 : 2 * max 2 (‖c‖ + R₀) < ‖deriv Z t‖ * R₀ := (div_lt_iff₀ hR₀).mp hgt
      linarith
    let ρ := (max 2 (‖c‖ + R₀) / ‖deriv Z t‖ + R₀ / 2) / 2
    have hρ0 : 0 < ρ := by unfold ρ; positivity
    have hρlt : ρ < R₀ / 2 := by unfold ρ; linarith
    have hρgt : max 2 (‖c‖ + R₀) / ‖deriv Z t‖ < ρ := by unfold ρ; linarith
    have hbd := hrad ρ hρ0 hρlt
    have hmul : max 2 (‖c‖ + R₀) < ρ * ‖deriv Z t‖ := (div_lt_iff₀ hpos_d).mp hρgt
    have hbd' : ‖deriv Z t‖ * ρ ≤ max 2 (‖c‖ + R₀) := (le_div_iff₀ hρ0).mp hbd
    linarith [mul_comm ρ ‖deriv Z t‖]
  have hZ_lip : ∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
      ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖ := by
    intro t₁ ht₁ t₂ ht₂
    have hcb : closedBall c (R₀ / 2) ⊆ ball c R₀ :=
      closedBall_subset_ball (by linarith)
    exact (convex_closedBall c (R₀ / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hZ_ana u (hcb hu)).differentiableAt)
      (fun u hu => hZ_deriv u hu) ht₂ ht₁
  exact ⟨hcrit, hgain, hdyn_floor, m, b, Z, hguided, hpull, hmatched, hZc_dist,
    hZ_bd, hZ_deriv, hZ_lip, hne, hapart⟩

/-- Original Theorem 2 (All 5 Open Cells — `SurgeryCircuitCoverage` Radial Obstruction):
On every `c ∉ attracting` with `¬Ample c`, for every `C ≥ 1`, `B ≥ 1`, and `m : ℕ`,
eventually at every `Low c C n` with `Circuit.mass n (Barrier.roots c n B) ≤ m`:
`B ≤ (12 * Circuit.scale m n) ^ m * ‖dyn c n‖`. -/
public theorem not_ample_circuit_radial_obstruction
    {c : ℂ} (hna : c ∉ attracting) (hnotA : ¬Ample c)
    {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      Low c C n →
      Cluster.mass n (Surgery.Barrier.roots c n B) ≤ m →
      B ≤ (12 * Surgery.Circuit.scale m n) ^ m * ‖dyn c n‖ :=
  Surgery.Circuit.radial_obstruction hna hnotA hC hB m

/-- Original Theorem 3 (Unconditional `ContactEscape` Sphere Derivative Blowup — ALL `c ∉ attracting`):
On every `c ∉ attracting`, for every component `H : ↑components` and every `B ≥ 1`:
1. There exists an escaping parameter `z ∉ M` strictly inside `ball c (dist c (central H).val)`;
2. Eventually in `n`, for every `R ≥ dist c (central H).val`, there exists `z ∈ sphere c R`
   with `B ^ n < ‖dyn z n‖`. -/
public theorem not_attracting_contact_escape_sphere_blowup
    {c : ℂ} (hna : c ∉ attracting) (H : ↑components) {B : ℝ} (hB : 1 ≤ B) :
    (∃ z : ℂ, z ∉ M ∧ dist z c < dist c (central H).val) ∧
    (∀ᶠ n : ℕ in atTop, ∀ R : ℝ, dist c (central H).val ≤ R →
      ∃ z ∈ sphere c R, B ^ n < ‖dyn z n‖) := by
  refine ⟨Visits.LocalSize.exterior_near hna H, ?_⟩
  filter_upwards [Visits.LocalSize.too_far hna H hB] with n hn R hR
  by_contra hall
  push Not at hall
  exact hn R hR hall

/-- Original Theorem 4 (Unconditional `RescaleSignedAvoid` Precritical Localization — ALL `c ∉ attracting`):
Under `Signed.Avoid c ξ j d`, any precritical root `(quad c)^[j + 1] z = 0` with `ξ * z ^ 2 = 1`
satisfies `d * ‖ξ - Signed.zeroSite c j‖ ≤ 2 * Signed.energy c j` and
`∀ i < j, d / 2 ≤ ‖Signed.slope c ξ i + ReturnJet.Reciprocal.coeff c i‖`. -/
public theorem not_attracting_signed_avoid_precritical_localization
    {c ξ z : ℂ} {j : ℕ} {d : ℝ}
    (hna : c ∉ attracting)
    (havoid : Rescaling.Span.Signed.Avoid c ξ j d)
    (hξ : ξ * z ^ 2 = 1)
    (hzero : (quad c)^[j + 1] z = 0) :
    d * ‖ξ - Rescaling.Span.Signed.zeroSite c j‖ ≤ 2 * Rescaling.Span.Signed.energy c j ∧
    ∀ i < j, d / 2 ≤ ‖Rescaling.Span.Signed.slope c ξ i + ReturnJet.Reciprocal.coeff c i‖ :=
  ⟨havoid.at_zero hna hξ hzero, fun _ hi => havoid.separated hi⟩

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction with Uniform Normal-Family Cauchy/Lipschitz
Lock on `Periods.hidden` Cells 4–5):
Upgrades Pass 160's `volume_infiniteReturns_eq_zero_iff_fivefold_hidden_macroscopic_matched_cells`
by attaching the uniform Cauchy derivative bound, uniform Lipschitz equicontinuity on
`closedBall c (R₀ / 2)`, quadratic center convergence, and derivative floor to Cells 4 and 5. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_hidden_normal_family_cells :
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z))} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_hidden_macroscopic_matched_cells]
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z))} =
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z))} := by
    ext c; constructor
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, hmac⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, hmac,
        hidden_macroscopic_pull_normal_family_cauchy_lipschitz_lock hinf hnotA hclr⟩
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, hmac, _⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, hmac⟩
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z))} =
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z))} := by
    ext c; constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, hmac⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, hmac,
        hidden_macroscopic_pull_normal_family_cauchy_lipschitz_lock hinf hnotA hclr⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, hmac, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hclr, hn12, hnest, hsh, hav, hmat, hmac⟩
  rw [h4, h5]

end

end MandelbrotArea.QuadTransferKoebeHiddenNormalFamilyCircuitBridge
