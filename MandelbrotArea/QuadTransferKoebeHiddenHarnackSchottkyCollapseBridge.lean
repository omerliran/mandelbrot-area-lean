module

public import MandelbrotArea.QuadTransferKoebeHiddenNormalFamilyCircuitBridge
public import MandelbrotArea.SurgeryHarnack
public import MandelbrotArea.SurgeryTwiceRatio
public import MandelbrotArea.UniformOmissions
public import MandelbrotArea.BackwardObstruction
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 162: `Periods.hidden` Uniform Harnack Collapse (`Z t → t`, `critical i t → 0`, `deriv Z t → 1`, `deriv (critical i) t → 0`), Transversality Sum Vanishing, and `SurgeryTwiceRatio` / `Omits` Schottky Comparability Lock

Building directly on Pass 161 (`QuadTransferKoebeHiddenNormalFamilyCircuitBridge.lean`), this module
applies `SurgeryHarnack` (`Surgery.Terminal.small_value`), Cauchy's derivative estimate,
`Periods.derivative_ratio`, `SurgeryTwiceRatio.ratio`, and `UniformOmissions` (`Punctures.Omits`
/ `Core.apply`) to the fixed-macroscopic-disk matched-guided branch family `{Z_k}` on
`Periods.hidden` (Cells 4–5):

1. **Original Theorem 1 (`hidden_macroscopic_harnack_uniform_collapse_and_deriv_lock` — Cells 4–5):**
   On every `c ∈ Periods.hidden` with `Renorm.InfiniteReturns c` and `¬Ample c`, there exist
   `R₁ > 0` (`ball c R₁ ⊆ Periods.hidden ⊆ M`, `∀ k, Schottky.clear c R₁ k`) and `η ∈ (0, 1)`
   such that for every `r, γ, ε > 0` and `s ∈ [0, 1)`, infinitely many matched-guided branches
   `(i, m, b, Z)` satisfy simultaneous uniform Harnack collapse on `closedBall c (s * (R₁ / 2))`:
   - `∀ t ∈ closedBall c (s * R₁), ‖Z t - t‖ < ε`,
   - `∀ t ∈ closedBall c (s * (R₁ / 2)), ‖critical (i + 1) t - Z t‖ < ε`,
   - `∀ t ∈ closedBall c (s * (R₁ / 2)), ‖critical i t‖ < ε`,
   and uniform Cauchy derivative collapse on `closedBall c (R₁ / 4)`:
   - `∀ t ∈ closedBall c (R₁ / 4), ‖deriv Z t - 1‖ < ε`,
   - `∀ t ∈ closedBall c (R₁ / 4), ‖deriv (critical i) t‖ < ε`,
   - `∀ t ∈ closedBall c (R₁ / 4), ‖deriv (critical (i + 1)) t - 1‖ < ε`.

2. **Original Theorem 2 (`hidden_matched_guided_dyn_blowup_and_transversality_sum_vanishing`):**
   Along the same matched-guided return indices on `Periods.hidden`, `‖dyn c i‖ → +∞` while
   `‖deriv (critical i) c‖ → 0`, forcing the finite transversality partial sums
   `∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹` to vanish along infinitely many indices.

3. **Original Theorem 3 (`hidden_twice_ratio_schottky_omits_comparability_lock`):**
   From `Surgery.Twice.ratio` and `Punctures.Omits` / `Core.apply`, every matched-guided pullback
   `Pull c R₁ i Z` on `ball c R₁ ⊆ Periods.hidden` produces an analytic ratio `F` omitting both
   `0` and `1` on `ball c R₁` with `F x * (Z x - x) = Z x - critical (i + 1) x`,
   `1 / (9 * (1 / η ^ 3) + 16) ≤ ‖1 - F c‖`, and an `i`-independent `Punctures.cost 2 1`
   Schottky comparability dichotomy between `‖Z x - critical (i + 1) x‖` and `‖Z x - x‖` across
   `closedBall c (R₁ / 2)`.

4. **Original Theorem 4 (`boundary_first_landing_unit_deriv_obstruction`):**
   Re-exports `Backward.obstruction` as a clean diagnostic showing the naive unit lower bound
   `1 ≤ ‖mulAt c z n‖` at first precritical landings fails on `frontier M \ attracting`
   (`n = 5`, `‖mulAt t z 5‖ < 1999 / 2000`).

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_hidden_harnack_schottky_cells`):**
   Upgrades Pass 161's exact 5-cell equivalence by attaching `HiddenHarnackSchottkyLock c` to
   Cells 4 and 5 (`Periods.hidden`).
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenHarnackSchottkyCollapseBridge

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
open MandelbrotArea.QuadTransferKoebeHiddenMatchedCarveRingBridge
open MandelbrotArea.QuadTransferKoebeHiddenNormalFamilyCircuitBridge

/-- Helper: Cauchy derivative bound on `closedBall c (R / 4)` from a uniform sup bound on
`closedBall c (3 * R / 8)`. -/
private lemma cauchy_deriv_bound_quarter {c : ℂ} {R B : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hf_ana : AnalyticOnNhd ℂ f (ball c (R / 2)))
    (hf_bd : ∀ w ∈ closedBall c (3 * R / 8), ‖f w‖ ≤ B) :
    ∀ t ∈ closedBall c (R / 4), ‖deriv f t‖ ≤ B / (R / 8) := by
  intro t ht
  have hρ0 : (0 : ℝ) < R / 8 := by positivity
  have hcb_sub : closedBall t (R / 8) ⊆ closedBall c (3 * R / 8) := by
    intro w hw
    rw [Metric.mem_closedBall] at hw ht ⊢
    linarith [dist_triangle w t c]
  have hcb_ball : closedBall t (R / 8) ⊆ ball c (R / 2) := by
    intro w hw
    have hw' := hcb_sub hw
    rw [Metric.mem_closedBall] at hw'
    rw [Metric.mem_ball]
    linarith
  have hdiff : DiffContOnCl ℂ f (ball t (R / 8)) := by
    refine ⟨(hf_ana.mono (ball_subset_closedBall.trans hcb_ball)).differentiableOn, ?_⟩
    rw [closure_ball t hρ0.ne']
    exact (hf_ana.mono hcb_ball).continuousOn
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hdiff
    (fun w hw => hf_bd w (hcb_sub (sphere_subset_closedBall hw)))

/-- Helper: `c ∈ Periods.hidden` gives a positive radius `R₁ > 0` with `ball c R₁ ⊆ Periods.hidden`
and `∀ k, Schottky.clear c R₁ k`. -/
private lemma hidden_ball_subset_and_clear {c : ℂ} (hhid : c ∈ Periods.hidden)
    (hclear : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ball c R₁ ⊆ Periods.hidden ∧ ∀ k : ℕ, Schottky.clear c R₁ k := by
  obtain ⟨R₀, hR₀, hcl⟩ := hclear
  obtain ⟨r₁, hr₁, hsub⟩ := Metric.isOpen_iff.mp Periods.hidden_open c hhid
  refine ⟨min R₀ r₁, lt_min hR₀ hr₁, (ball_subset_ball (min_le_right R₀ r₁)).trans hsub, ?_⟩
  intro k t ht i hi
  exact hcl k t (ball_subset_ball (min_le_left R₀ r₁) ht) i hi

/-- Original Theorem 1 (Cells 4–5 `Periods.hidden` Uniform Harnack Collapse & Cauchy Derivative
Collapse Lock):
On every `c ∈ Periods.hidden` with `Renorm.InfiniteReturns c` and `¬Ample c`, there exist a
fixed macroscopic radius `R₁ > 0` (`ball c R₁ ⊆ Periods.hidden`, `∀ k, Schottky.clear c R₁ k`)
and `η ∈ (0, 1)` such that for every `r, γ, ε > 0` and `s ∈ [0, 1)`, infinitely many
matched-guided branches `(i, m, b, Z)` satisfy:
- uniform Harnack collapse `‖Z t - t‖ < ε` on `closedBall c (s * R₁)`,
- uniform Harnack collapse `‖critical (i + 1) t - Z t‖ < ε` and `‖critical i t‖ < ε` on
  `closedBall c (s * (R₁ / 2))`,
- uniform Cauchy derivative collapse `‖deriv Z t - 1‖ < ε`, `‖deriv (critical i) t‖ < ε`, and
  `‖deriv (critical (i + 1)) t - 1‖ < ε` on `closedBall c (R₁ / 4)`. -/
public theorem hidden_macroscopic_harnack_uniform_collapse_and_deriv_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hhid : c ∈ Periods.hidden) (hnotA : ¬Ample c)
    (hclear : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) :
    ∃ R₁ η : ℝ, 0 < R₁ ∧ 0 < η ∧ η < 1 ∧
      ball c R₁ ⊆ Periods.hidden ∧
      (∀ k : ℕ, Schottky.clear c R₁ k) ∧
      (∀ i : ℕ, R₁ ≤ Contacts.proximity c i) ∧
      ∀ {r γ ε s : ℝ}, 0 < r → 0 < γ → 0 < ε → 0 ≤ s → s < 1 →
        ∃ᶠ i : ℕ in atTop,
          ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
          η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
          ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
            Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
            Gap.Matched c (Z c) i b η ∧
            (∀ t ∈ closedBall c (s * R₁), ‖Z t - t‖ < ε) ∧
            (∀ t ∈ closedBall c (s * (R₁ / 2)), ‖critical (i + 1) t - Z t‖ < ε) ∧
            (∀ t ∈ closedBall c (s * (R₁ / 2)), ‖critical i t‖ < ε) ∧
            (∀ t ∈ closedBall c (R₁ / 4), ‖deriv Z t - 1‖ < ε) ∧
            (∀ t ∈ closedBall c (R₁ / 4), ‖deriv (critical i) t‖ < ε) ∧
            (∀ t ∈ closedBall c (R₁ / 4), ‖deriv (critical (i + 1)) t - 1‖ < ε) := by
  obtain ⟨R₁, hR₁, hball_hid, hcl₁⟩ := hidden_ball_subset_and_clear hhid hclear
  obtain ⟨R₀, η, hR₀, hη0, hη1, hcl₀, hprox₀, hfreq⟩ :=
    hidden_macroscopic_pull_normal_family_cauchy_lipschitz_lock hinf hnotA ⟨R₁, hR₁, hcl₁⟩
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hR_le₀ : R ≤ R₀ := min_le_left R₀ R₁
  have hR_le₁ : R ≤ R₁ := min_le_right R₀ R₁
  have hball_hid' : ball c R ⊆ Periods.hidden := (ball_subset_ball hR_le₁).trans hball_hid
  have hball_M : ball c R ⊆ M := hball_hid'.trans (fun _ hx => interior_subset hx.1)
  have hcl : ∀ k : ℕ, Schottky.clear c R k :=
    fun k t ht i hi => hcl₁ k t (ball_subset_ball hR_le₁ ht) i hi
  have hprox : ∀ i : ℕ, R ≤ Contacts.proximity c i := fun i => hR_le₀.trans (hprox₀ i)
  refine ⟨R, η, hR, hη0, hη1, hball_hid', hcl, hprox, ?_⟩
  intro r γ ε s hr hγ hε hs0 hs1
  let M₀ : ℝ := max 2 (‖c‖ + R₀)
  let A₁ : ℝ := M₀ + ‖c‖ + R + 1
  let A₂ : ℝ := 2 + M₀ + 1
  let s' : ℝ := max s (3 / 4)
  have hs'0 : 0 ≤ s' := le_trans (by norm_num) (le_max_right s (3 / 4))
  have hs'1 : s' < 1 := max_lt hs1 (by norm_num)
  let ε₁ : ℝ := min (min ε (ε ^ 2 / 2)) (ε * (R / 8) / 4)
  have hε₁ : 0 < ε₁ := lt_min (lt_min hε (by positivity)) (by positivity)
  let ε_crit : ℝ := min ε (ε * (R / 8) / 2)
  have hε_crit : 0 < ε_crit := lt_min hε (by positivity)
  let ε_half : ℝ := min ε₁ (ε_crit ^ 2 / 2)
  have hε_half : 0 < ε_half := lt_min hε₁ (by positivity)
  obtain ⟨σ₁, hσ₁, hsmall₁⟩ := Surgery.Terminal.small_value hs'0 hs'1 hε_half A₁
  obtain ⟨σ₂, hσ₂, hsmall₂⟩ := Surgery.Terminal.small_value hs'0 hs'1 hε_half A₂
  let C₁ : ℝ := 9 * (1 / η ^ 3) + 16
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  let C₂ : ℝ := 1 + C₁
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  let r' : ℝ := min r (min (Real.sqrt (σ₁ / (2 * C₁))) (Real.sqrt (σ₂ / (2 * C₂))))
  have hr' : 0 < r' := lt_min hr (lt_min (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity)))
  refine (hfreq (δ := 1) (r := r') (γ := γ) (T := 1) (ε := 1)
    one_pos hr' hγ le_rfl one_pos).mono ?_
  rintro i ⟨hcrit_r', hgain, hdyn_fl, m, b, Z, hguided, hpull, hmatched, hZc_dist,
    hZ_bd₀, _, _, hne₀, _⟩
  have hcrit_r : ‖critical i c‖ < r := hcrit_r'.trans_le (min_le_left _ _)
  have hcrit_sq₁ : C₁ * ‖critical i c‖ ^ 2 < σ₁ := by
    have h1 : ‖critical i c‖ < Real.sqrt (σ₁ / (2 * C₁)) :=
      hcrit_r'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ‖critical i c‖ ^ 2 < σ₁ / (2 * C₁) := by
      have hsq := sq_lt_sq' (by linarith [norm_nonneg (critical i c), Real.sqrt_nonneg (σ₁ / (2 * C₁))]) h1
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 : C₁ * ‖critical i c‖ ^ 2 < σ₁ / 2 := by
      have := mul_lt_mul_of_pos_left h2 hC₁
      have hsimp : C₁ * (σ₁ / (2 * C₁)) = σ₁ / 2 := by field_simp
      linarith
    linarith
  have hcrit_sq₂ : C₂ * ‖critical i c‖ ^ 2 < σ₂ := by
    have h1 : ‖critical i c‖ < Real.sqrt (σ₂ / (2 * C₂)) :=
      hcrit_r'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ‖critical i c‖ ^ 2 < σ₂ / (2 * C₂) := by
      have hsq := sq_lt_sq' (by linarith [norm_nonneg (critical i c), Real.sqrt_nonneg (σ₂ / (2 * C₂))]) h1
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 : C₂ * ‖critical i c‖ ^ 2 < σ₂ / 2 := by
      have := mul_lt_mul_of_pos_left h2 hC₂
      have hsimp : C₂ * (σ₂ / (2 * C₂)) = σ₂ / 2 := by field_simp
      linarith
    linarith
  have hsub_R_prox : ball c R ⊆ ball c (Contacts.proximity c i) := ball_subset_ball (hprox i)
  have hpull_R : Pull c R i Z := ⟨hpull.ana.mono hsub_R_prox, fun t ht => hpull.ends t (hsub_R_prox ht)⟩
  -- 1. Harnack on f₁(t) = Z t - t on ball c R
  have hf₁_ana : AnalyticOnNhd ℂ (fun t => Z t - t) (ball c R) :=
    hpull_R.ana.fun_sub analyticOnNhd_id
  have hf₁_nz : ∀ t ∈ ball c R, Z t - t ≠ 0 :=
    fun t ht => sub_ne_zero.mpr (hpull_R.ne (hcl (i + 1)) (Nat.lt_succ_self i) t ht)
  have hf₁_bd : ∀ t ∈ ball c R, ‖Z t - t‖ < A₁ := by
    intro t ht
    have hZ : ‖Z t‖ ≤ M₀ := hZ_bd₀ t (ball_subset_ball hR_le₀ ht)
    have ht_norm : ‖t‖ ≤ ‖c‖ + R := by
      rw [Metric.mem_ball, dist_eq_norm] at ht
      linarith [norm_sub_norm_le t c]
    have htri : ‖Z t - t‖ ≤ ‖Z t‖ + ‖t‖ := norm_sub_le (Z t) t
    unfold A₁
    linarith
  have hf₁_c : ‖Z c - c‖ < σ₁ := by
    rw [← dist_eq_norm]
    exact hZc_dist.trans_lt hcrit_sq₁
  have hZ_sub_small : ∀ t ∈ closedBall c (s' * R), ‖Z t - t‖ < ε_half :=
    fun t ht => hsmall₁ (f := fun t => Z t - t) hR hf₁_ana hf₁_nz hf₁_bd hf₁_c ht
  -- 2. Harnack on f₂(t) = critical (i + 1) t - Z t on ball c (R / 2)
  have hR2 : (0 : ℝ) < R / 2 := by positivity
  have hsub_R2_R : ball c (R / 2) ⊆ ball c R := ball_subset_ball (by linarith)
  have hsub_R2_cb : ball c (R / 2) ⊆ closedBall c (R₀ / (1 + 1)) := by
    intro t ht
    rw [Metric.mem_ball] at ht
    rw [Metric.mem_closedBall]
    linarith
  have hf₂_ana : AnalyticOnNhd ℂ (fun t => critical (i + 1) t - Z t) (ball c (R / 2)) :=
    fun x hx => ((critical_entire (i + 1)).analyticAt x).sub (hpull_R.ana x (hsub_R2_R hx))
  have hf₂_nz : ∀ t ∈ ball c (R / 2), critical (i + 1) t - Z t ≠ 0 := by
    intro t ht
    exact sub_ne_zero.mpr (hne₀ t (hsub_R2_cb ht)).symm
  have hf₂_bd : ∀ t ∈ ball c (R / 2), ‖critical (i + 1) t - Z t‖ < A₂ := by
    intro t ht
    have hcrit_le : ‖critical (i + 1) t‖ ≤ 2 := critical_bound (hball_M (hsub_R2_R ht)) (i + 1)
    have hZ : ‖Z t‖ ≤ M₀ := hZ_bd₀ t (ball_subset_ball hR_le₀ (hsub_R2_R ht))
    have htri : ‖critical (i + 1) t - Z t‖ ≤ ‖critical (i + 1) t‖ + ‖Z t‖ := norm_sub_le _ _
    unfold A₂
    linarith
  have hf₂_c : ‖critical (i + 1) c - Z c‖ < σ₂ := by
    have heq : critical (i + 1) c - Z c = (critical i c) ^ 2 + (c - Z c) := by
      rw [critical_eq (i + 1), Function.iterate_succ_apply', quad, ← critical_eq]
      ring
    rw [heq]
    have h1 : ‖(critical i c) ^ 2 + (c - Z c)‖ ≤ ‖critical i c‖ ^ 2 + dist (Z c) c := by
      calc ‖(critical i c) ^ 2 + (c - Z c)‖
          ≤ ‖(critical i c) ^ 2‖ + ‖c - Z c‖ := norm_add_le _ _
        _ = ‖critical i c‖ ^ 2 + dist (Z c) c := by
            rw [norm_pow, dist_comm, dist_eq_norm]
    have h2 : ‖critical i c‖ ^ 2 + dist (Z c) c ≤ C₂ * ‖critical i c‖ ^ 2 := by
      unfold C₂ C₁
      linarith
    exact (h1.trans h2).trans_lt hcrit_sq₂
  have hdiff_small : ∀ t ∈ closedBall c (s' * (R / 2)), ‖critical (i + 1) t - Z t‖ < ε_half :=
    fun t ht => hsmall₂ (f := fun t => critical (i + 1) t - Z t) hR2 hf₂_ana hf₂_nz hf₂_bd hf₂_c ht
  -- 3. Combined bounds on closedBall c (s' * (R / 2))
  have hcrit_small : ∀ t ∈ closedBall c (s' * (R / 2)), ‖critical i t‖ < ε_crit := by
    intro t ht
    have ht_R : t ∈ closedBall c (s' * R) :=
      closedBall_subset_closedBall (by nlinarith) ht
    have h1 := hdiff_small t ht
    have h2 := hZ_sub_small t ht_R
    have heq : (critical i t) ^ 2 = (critical (i + 1) t - Z t) + (Z t - t) := by
      rw [critical_eq (i + 1), Function.iterate_succ_apply', quad, ← critical_eq]
      ring
    have hsq : ‖critical i t‖ ^ 2 < ε_crit ^ 2 := by
      calc ‖critical i t‖ ^ 2 = ‖(critical i t) ^ 2‖ := (norm_pow _ 2).symm
        _ = ‖(critical (i + 1) t - Z t) + (Z t - t)‖ := by rw [heq]
        _ ≤ ‖critical (i + 1) t - Z t‖ + ‖Z t - t‖ := norm_add_le _ _
        _ < ε_half + ε_half := add_lt_add h1 h2
        _ ≤ ε_crit ^ 2 / 2 + ε_crit ^ 2 / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
        _ = ε_crit ^ 2 := by ring
    nlinarith [norm_nonneg (critical i t), hε_crit]
  -- 4. Cauchy derivative bounds on closedBall c (R / 4)
  have h38_sub : closedBall c (3 * R / 8) ⊆ closedBall c (s' * (R / 2)) := by
    apply closedBall_subset_closedBall
    have h34 : (3 / 4 : ℝ) ≤ s' := le_max_right s (3 / 4)
    nlinarith
  have h38_sub_R : closedBall c (3 * R / 8) ⊆ closedBall c (s' * R) :=
    h38_sub.trans (closedBall_subset_closedBall (by nlinarith))
  have hε_half_le_d : ε_half ≤ ε * (R / 8) / 4 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hderiv_Z : ∀ t ∈ closedBall c (R / 4), ‖deriv Z t - 1‖ < ε := by
    intro t ht
    have hbd := cauchy_deriv_bound_quarter hR (hf₁_ana.mono hsub_R2_R)
      (fun w hw => (hZ_sub_small w (h38_sub_R hw)).le) t ht
    have hder : deriv (fun w => Z w - w) t = deriv Z t - 1 := by
      have hda : DifferentiableAt ℂ Z t :=
        (hpull_R.ana t (closedBall_subset_ball (by linarith) ht)).differentiableAt
      exact (hda.hasDerivAt.fun_sub (hasDerivAt_id' t)).deriv
    rw [hder] at hbd
    have hlt : ε_half / (R / 8) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [hε_half_le_d, mul_pos hε (show (0 : ℝ) < R / 8 by positivity)]
    exact hbd.trans_lt hlt
  have hderiv_crit : ∀ t ∈ closedBall c (R / 4), ‖deriv (critical i) t‖ < ε := by
    intro t ht
    have hbd := cauchy_deriv_bound_quarter hR (fun x _ => (critical_entire i).analyticAt x)
      (fun w hw => (hcrit_small w (h38_sub hw)).le) t ht
    have hlt : ε_crit / (R / 8) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hle : ε_crit ≤ ε * (R / 8) / 2 := min_le_right _ _
      linarith [mul_pos hε (show (0 : ℝ) < R / 8 by positivity)]
    exact hbd.trans_lt hlt
  have hderiv_crit_succ : ∀ t ∈ closedBall c (R / 4), ‖deriv (critical (i + 1)) t - 1‖ < ε := by
    intro t ht
    have hf3_ana : AnalyticOnNhd ℂ (fun w => critical (i + 1) w - w) (ball c (R / 2)) :=
      fun x _ => ((critical_entire (i + 1)).analyticAt x).sub analyticAt_id
    have hf3_bd : ∀ w ∈ closedBall c (3 * R / 8), ‖critical (i + 1) w - w‖ ≤ 2 * ε_half := by
      intro w hw
      have heq : critical (i + 1) w - w = (critical (i + 1) w - Z w) + (Z w - w) := by ring
      rw [heq]
      exact (norm_add_le _ _).trans (by
        linarith [hdiff_small w (h38_sub hw), hZ_sub_small w (h38_sub_R hw)])
    have hbd := cauchy_deriv_bound_quarter hR hf3_ana hf3_bd t ht
    have hder : deriv (fun w => critical (i + 1) w - w) t = deriv (critical (i + 1)) t - 1 := by
      have hda : DifferentiableAt ℂ (critical (i + 1)) t := critical_entire (i + 1) t
      exact (hda.hasDerivAt.fun_sub (hasDerivAt_id' t)).deriv
    rw [hder] at hbd
    have hlt : (2 * ε_half) / (R / 8) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [hε_half_le_d, mul_pos hε (show (0 : ℝ) < R / 8 by positivity)]
    exact hbd.trans_lt hlt
  have hs_le : s ≤ s' := le_max_left s (3 / 4)
  have hε_half_le : ε_half ≤ ε := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  exact ⟨hcrit_r, hgain, hdyn_fl, m, b, Z, hguided, hpull, hmatched,
    fun t ht => (hZ_sub_small t (closedBall_subset_closedBall (by nlinarith) ht)).trans_le hε_half_le,
    fun t ht => (hdiff_small t (closedBall_subset_closedBall (by nlinarith) ht)).trans_le hε_half_le,
    fun t ht => (hcrit_small t (closedBall_subset_closedBall (by nlinarith) ht)).trans_le (min_le_left _ _),
    hderiv_Z, hderiv_crit, hderiv_crit_succ⟩

/-- Original Theorem 2 (Cells 4–5 `Periods.hidden` Dynamical Derivative Blowup and Finite
Transversality Sum Vanishing):
On every `c ∈ Periods.hidden` with `Renorm.InfiniteReturns c` and `¬Ample c`, along infinitely
many matched-guided return indices `i`, `‖dyn c i‖` blows up arbitrarily large while
`‖deriv (critical i) c‖` and the finite transversality partial sum
`∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹` both vanish arbitrarily close to `0`. -/
public theorem hidden_matched_guided_dyn_blowup_and_transversality_sum_vanishing
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hhid : c ∈ Periods.hidden) (hnotA : ¬Ample c)
    (hclear : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) :
    ∀ {M ε : ℝ}, 0 < M → 0 < ε →
      ∃ᶠ i : ℕ in atTop,
        M < ‖dyn c i‖ ∧
        ‖deriv (critical i) c‖ < ε ∧
        ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ < ε := by
  obtain ⟨R₁, η, hR₁, hη0, hη1, _, hcl, _, hfreq⟩ :=
    hidden_macroscopic_harnack_uniform_collapse_and_deriv_lock hinf hhid hnotA hclear
  intro M ε hM hε
  have hdyn_nz : ∀ n : ℕ, dyn c n ≠ 0 := by
    intro n
    induction n with
    | zero => simp [Periods.dyn, orbit]
    | succ n ih =>
      rw [Periods.dyn_succ]
      have hcrit_nz : critical n c ≠ 0 := hcl (n + 1) c (mem_ball_self hR₁) n (Nat.lt_succ_self n)
      exact mul_ne_zero (mul_ne_zero two_ne_zero hcrit_nz) ih
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hM_le : M ≤ M' := le_max_left M 1
  have h1_le : 1 ≤ M' := le_max_right M 1
  let r : ℝ := (η ^ 3 / 256) / (2 * M')
  have hr : 0 < r := by unfold r; positivity
  refine (hfreq (r := r) (γ := 1) (ε := ε) (s := 0) hr one_pos hε le_rfl one_pos).mono ?_
  rintro i ⟨hcrit_r, _, hdyn_fl, _, _, _, _, _, _, _, _, _, _, hderiv_crit, _⟩
  have hdyn_big : M' < ‖dyn c i‖ := by
    rw [Periods.dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat] at hdyn_fl
    have hpos_c : 0 < ‖critical i c‖ :=
      norm_pos_iff.mpr (hcl (i + 1) c (mem_ball_self hR₁) i (Nat.lt_succ_self i))
    have hlt1 : 2 * ‖critical i c‖ * M' < η ^ 3 / 256 := by
      have := mul_lt_mul_of_pos_left hcrit_r (show (0 : ℝ) < 2 * M' by positivity)
      have hsimp : 2 * M' * r = η ^ 3 / 256 := by unfold r; field_simp
      linarith
    have hlt2 : 2 * ‖critical i c‖ * M' < 2 * ‖critical i c‖ * ‖dyn c i‖ := hlt1.trans_le hdyn_fl
    exact lt_of_mul_lt_mul_left hlt2 (by positivity)
  have hderiv_c : ‖deriv (critical i) c‖ < ε :=
    hderiv_crit c (mem_closedBall_self (by positivity))
  have hsum_small : ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ < ε := by
    rw [← Periods.derivative_ratio hdyn_nz i, norm_div]
    have hdyn_ge1 : (1 : ℝ) ≤ ‖dyn c i‖ := h1_le.trans hdyn_big.le
    calc ‖deriv (critical i) c‖ / ‖dyn c i‖
        ≤ ‖deriv (critical i) c‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) one_pos hdyn_ge1
      _ = ‖deriv (critical i) c‖ := div_one _
      _ < ε := hderiv_c
  exact ⟨hM_le.trans_lt hdyn_big, hderiv_c, hsum_small⟩

/-- Original Theorem 3 (Cells 4–5 `Periods.hidden` `SurgeryTwiceRatio` & `Punctures.Omits`
Schottky Comparability Lock):
On `ball c R₁ ⊆ Periods.hidden` where `∀ k, Schottky.clear c R₁ k`, every matched-guided pullback
`Pull c R₁ i Z` produces an analytic function `F` omitting both `0` and `1` on `ball c R₁`
(`Punctures.Omits F c R₁`) with `F x * (Z x - x) = Z x - critical (i + 1) x`,
`1 / (9 * (1 / η ^ 3) + 16) ≤ ‖1 - F c‖`, and an `i`-independent `Punctures.cost 2 1` Schottky
comparability dichotomy between `‖Z x - critical (i + 1) x‖` and `‖Z x - x‖` on
`closedBall c (R₁ / 2)`. -/
public theorem hidden_twice_ratio_schottky_omits_comparability_lock
    {c : ℂ} {R₁ η : ℝ} {i : ℕ} {Z : ℂ → ℂ}
    (hR₁ : 0 < R₁) (hη0 : 0 < η)
    (hcl : ∀ k : ℕ, Schottky.clear c R₁ k)
    (hpull : Pull c R₁ i Z)
    (hZc_dist : dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2) :
    ∃ F : ℂ → ℂ,
      Punctures.Omits F c R₁ ∧
      Punctures.Omits (fun x => (F x)⁻¹) c R₁ ∧
      (∀ x ∈ ball c R₁, F x * (Z x - x) = Z x - critical (i + 1) x) ∧
      1 / (9 * (1 / η ^ 3) + 16) ≤ ‖1 - F c‖ ∧
      ((∀ x ∈ closedBall c (R₁ / 2),
          ‖Z x - critical (i + 1) x‖ ≤ Punctures.cost 2 1 * ‖Z x - x‖) ∨
       (∀ x ∈ closedBall c (R₁ / 2),
          ‖Z x - x‖ ≤ Punctures.cost 2 1 * ‖Z x - critical (i + 1) x‖)) := by
  obtain ⟨F, hF_ana, hF_eq, hF_one, hF_zero⟩ := Surgery.Twice.ratio le_rfl (hcl i) hpull
  have hF_omits : Punctures.Omits F c R₁ := by
    refine ⟨hF_ana, ?_, ?_⟩
    · intro x hx h0
      exact hcl (i + 1 + i + 1) x hx (i + 1 + i) (Nat.lt_succ_self _) (hF_zero x hx h0)
    · intro x hx h1
      exact hcl (i + 1) x hx i (Nat.lt_succ_self _) ((hF_one x hx).mp h1)
  have hF_inv_omits : Punctures.Omits (fun x => (F x)⁻¹) c R₁ := hF_omits.inv
  have hZc_ne : Z c - c ≠ 0 :=
    sub_ne_zero.mpr (hpull.ne (hcl (i + 1)) (Nat.lt_succ_self i) c (mem_ball_self hR₁))
  have h1mFc : 1 / (9 * (1 / η ^ 3) + 16) ≤ ‖1 - F c‖ := by
    have hmul : (1 - F c) * (Z c - c) = (critical i c) ^ 2 := by
      have hFc := hF_eq c (mem_ball_self hR₁)
      have hcs : critical (i + 1) c = (critical i c) ^ 2 + c := by
        rw [critical_eq (i + 1), Function.iterate_succ_apply', quad, ← critical_eq]
      linear_combination -hFc + hcs
    have hnorm_eq : ‖1 - F c‖ * ‖Z c - c‖ = ‖critical i c‖ ^ 2 := by
      rw [← norm_mul, hmul, norm_pow]
    have hCpos : 0 < 9 * (1 / η ^ 3) + 16 := by positivity
    have hZpos : 0 < ‖Z c - c‖ := norm_pos_iff.mpr hZc_ne
    rw [dist_eq_norm] at hZc_dist
    rw [div_le_iff₀ hCpos]
    nlinarith [hnorm_eq, hZc_dist]
  have hcore : Punctures.Core c R₁ (R₁ / 2) (R₁ / 2) 2 :=
    ⟨by positivity, by linarith, by linarith⟩
  have hdich :
      (∀ x ∈ closedBall c (R₁ / 2),
        ‖Z x - critical (i + 1) x‖ ≤ Punctures.cost 2 1 * ‖Z x - x‖) ∨
      (∀ x ∈ closedBall c (R₁ / 2),
        ‖Z x - x‖ ≤ Punctures.cost 2 1 * ‖Z x - critical (i + 1) x‖) := by
    by_cases hle : ‖F c‖ ≤ 1
    · left
      intro x hx
      have hFx := hcore.apply (mem_closedBall_self (by positivity)) hx hF_omits le_rfl hle
      rw [← hF_eq x (hcore.inside hx), norm_mul]
      exact mul_le_mul_of_nonneg_right hFx (norm_nonneg _)
    · right
      push Not at hle
      have hinv_le : ‖(F c)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hle.le
      intro x hx
      have hFx_inv := hcore.apply (mem_closedBall_self (by positivity)) hx hF_inv_omits le_rfl hinv_le
      have hFx_nz : F x ≠ 0 := hF_omits.nz x (hcore.inside hx)
      have hrew : Z x - x = (F x)⁻¹ * (Z x - critical (i + 1) x) := by
        rw [← hF_eq x (hcore.inside hx), ← mul_assoc, inv_mul_cancel₀ hFx_nz, one_mul]
      rw [hrew, norm_mul]
      exact mul_le_mul_of_nonneg_right hFx_inv (norm_nonneg _)
  exact ⟨F, hF_omits, hF_inv_omits, hF_eq, h1mFc, hdich⟩

/-- Original Theorem 4 (Boundary Diagnostic — First-Landing Unit-Derivative Obstruction):
Re-exports `Backward.obstruction` showing that the naive unit lower bound `1 ≤ ‖mulAt c z n‖`
for dynamical derivatives at first precritical landings fails on `frontier M \ attracting`
(at a real neutral parameter `t ∈ Backward.box` with `n = 5` and `‖mulAt t z 5‖ < 1999 / 2000`). -/
public theorem boundary_first_landing_unit_deriv_obstruction :
    ∃ t ∈ Backward.box, (t : ℂ) ∈ Periods.neutral ∧ (t : ℂ) ∈ frontier M ∧
      (t : ℂ) ∉ attracting ∧
      ∃ z : ℂ, (quad (t : ℂ))^[5] z = 0 ∧ ‖Periods.mulAt (t : ℂ) z 5‖ < 1999 / 2000 :=
  Backward.obstruction

/-- Bundled Pass 162 Harnack Collapse + Transversality Vanishing + Schottky Ratio Comparability
lock on `Periods.hidden` (Cells 4–5). -/
@[expose] public def HiddenHarnackSchottkyLock (c : ℂ) : Prop :=
  (∃ R₁ η : ℝ, 0 < R₁ ∧ 0 < η ∧ η < 1 ∧
    ball c R₁ ⊆ Periods.hidden ∧
    (∀ k : ℕ, Schottky.clear c R₁ k) ∧
    (∀ i : ℕ, R₁ ≤ Contacts.proximity c i) ∧
    ∀ {r γ ε s : ℝ}, 0 < r → 0 < γ → 0 < ε → 0 ≤ s → s < 1 →
      ∃ᶠ i : ℕ in atTop,
        ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
        η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
        ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
          Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
          Gap.Matched c (Z c) i b η ∧
          (∀ t ∈ closedBall c (s * R₁), ‖Z t - t‖ < ε) ∧
          (∀ t ∈ closedBall c (s * (R₁ / 2)), ‖critical (i + 1) t - Z t‖ < ε) ∧
          (∀ t ∈ closedBall c (s * (R₁ / 2)), ‖critical i t‖ < ε) ∧
          (∀ t ∈ closedBall c (R₁ / 4), ‖deriv Z t - 1‖ < ε) ∧
          (∀ t ∈ closedBall c (R₁ / 4), ‖deriv (critical i) t‖ < ε) ∧
          (∀ t ∈ closedBall c (R₁ / 4), ‖deriv (critical (i + 1)) t - 1‖ < ε)) ∧
  (∀ {M ε : ℝ}, 0 < M → 0 < ε →
    ∃ᶠ i : ℕ in atTop,
      M < ‖dyn c i‖ ∧
      ‖deriv (critical i) c‖ < ε ∧
      ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ < ε)

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction with Pass 162 Uniform Harnack Collapse,
Transversality Sum Vanishing, and `SurgeryTwiceRatio` / `Omits` Schottky Lock on `Periods.hidden`
Cells 4–5):
Upgrades Pass 161's `volume_infiniteReturns_eq_zero_iff_fivefold_hidden_normal_family_cells` by
attaching `HiddenHarnackSchottkyLock c` to Cells 4 and 5 (`Periods.hidden`). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_hidden_harnack_schottky_cells :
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c} = 0 ∧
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_hidden_normal_family_cells]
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf,
        ⟨hidden_macroscopic_harnack_uniform_collapse_and_deriv_lock hinf hhid hnotA hcl,
         hidden_matched_guided_dyn_blowup_and_transversality_sum_vanishing hinf hhid hnotA hcl⟩⟩
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, _⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf⟩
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, hcas, hshl, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf⟩
      exact ⟨hinf, hhid, hcas, hshl, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf,
        ⟨hidden_macroscopic_harnack_uniform_collapse_and_deriv_lock hinf hhid hnotA hcl,
         hidden_matched_guided_dyn_blowup_and_transversality_sum_vanishing hinf hhid hnotA hcl⟩⟩
    · rintro ⟨hinf, hhid, hcas, hshl, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, _⟩
      exact ⟨hinf, hhid, hcas, hshl, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf⟩
  rw [h4, h5]

end
end MandelbrotArea.QuadTransferKoebeHiddenHarnackSchottkyCollapseBridge
