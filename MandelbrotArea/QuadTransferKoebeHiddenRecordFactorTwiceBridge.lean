module

public import MandelbrotArea.QuadTransferKoebeHiddenHarnackSchottkyCollapseBridge
public import MandelbrotArea.RescaleFactorTerminal
public import MandelbrotArea.SurgeryTwiceEstimate
public import MandelbrotArea.SurgeryTwiceGap
public import MandelbrotArea.SurgeryLayerObstruction
public import MandelbrotArea.SurgeryAngularObstruction
public import MandelbrotArea.SurgeryLocalProductObstruction
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 163: `Periods.hidden` Record-Return `RescaleFactorTerminal` + Harnack + `SurgeryTwiceRatio`/`Omits` Lock, Cell 1 `StrictInterior` `Surgery.Twice` Crowd-Blowup Obstruction, and Universal `Layer` / `Angular` / `LocalProduct` Obstructions

Building directly on Pass 162 (`QuadTransferKoebeHiddenHarnackSchottkyCollapseBridge.lean`), this
module exploits six previously unused prebuilt non-`Missing`, non-`NoTwelve` complex-plane modules
(`RescaleFactorTerminal`, `SurgeryTwiceEstimate`, `SurgeryTwiceGap`, `SurgeryLayerObstruction`,
`SurgeryAngularObstruction`, and `SurgeryLocalProductObstruction`):

1. **Original Theorem 1 (`hidden_record_return_factor_terminal_harnack_schottky_lock` — Cells 4–5 `Periods.hidden`):**
   Using `Rescaling.Span.Factor.terminal` (which requires neither `Guided`, `Matched`, nor
   `¬Ample`!), `Schottky.moving`, `Surgery.Terminal.small_value`, Cauchy's derivative estimate,
   and `Surgery.Twice.ratio` + `Punctures.Omits` / `Core.apply`, proves that on every
   `c ∈ Periods.hidden` with `Renorm.InfiniteReturns c`, for every `B ≥ 1`, there exist `C ≥ 1`
   and `R₁ > 0` (`ball c R₁ ⊆ Periods.hidden`, `∀ k, Schottky.clear c R₁ k`) such that at
   **every** `B`-record return `i` (`∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖`), there exists
   a holomorphic pullback `Pull c R₁ i Z` with `dist (Z c) c ≤ C * ‖critical i c‖ ^ 2`,
   uniform sup bound `max 2 (‖c‖ + R₁)`, an analytic `F` omitting `0` and `1` on `ball c R₁`
   with `F x * (Z x - x) = Z x - critical (i + 1) x`, `1 / C ≤ ‖1 - F c‖`, and the
   `i`-independent `Punctures.cost 2 1` Schottky comparability dichotomy on `closedBall c (R₁ / 2)`;
   furthermore, infinitely many exact `B = 1` record returns exist with `‖critical i c‖ → 0`,
   forcing uniform Harnack collapse `Z t → t` on `closedBall c (s * R₁)` and `deriv Z t → 1` on
   `closedBall c (R₁ / 4)`.

2. **Original Theorem 2 (`strictInterior_twice_window_obstruction_and_crowd_blowup` — Cell 1 `StrictInterior` & All 5 Open Cells):**
   Pairs `Surgery.Twice.obstruction` and `Surgery.Twice.gap` with `c ∉ attracting ∧ ¬Ample c`
   and specializes to Cell 1 (`StrictInteriorMacroscopicWindowPeer c`): at every sufficiently late
   active scale `(U k, r k)` where `Low c A (period (U k) + m)` holds (`m ≤ period (U k)`) with
   `Cluster.Nearest c (period (U k)) (U k)` and the two `Schottky.clear` disks, **no** `Finset`
   of cardinality `≤ q` can cover `Surgery.Windows.Covers c (period (U k) + m) ((1 + δ) * dist c (central (U k)).val)`
   (unbounded center-crowding blowup), and `Twice.gap` yields a complete `¬Low c A` blackout on
   `[period G, min (2 * period G) n]` whenever a bounded cover exists.

3. **Original Theorem 3 (`not_ample_layer_and_angular_obstruction_locks` — All 5 Open Cells):**
   Unconditionally on every `c ∉ attracting` with `¬Ample c`, combines `Surgery.Layer.obstruction`
   + `Surgery.Layer.automatic` (automatic `ballMass` vs `size` lower bound at every late `Low c C n`
   and `Cluster.Nearest c n H`) and `Surgery.Angular.obstruction` (no uniform angular equidistribution
   of nearby centers across any unit direction `‖x‖ = 1`).

4. **Original Theorem 4 (`not_ample_local_product_witness_lock` — All 5 Open Cells):**
   Unconditionally on every `c ∈ exceptional` with `¬Ample c`, `Surgery.LocalProduct.obstruction`
   forces `Surgery.LocalProduct.Witness c n i j A C` at every late bounded-derivative,
   positive-gain return.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_record_factor_twice_cells`):**
   Upgrades Pass 162's exact 5-cell equivalence by attaching `HiddenRecordFactorLock c` to Cells 4–5
   and `NotAmpleTwiceLayerAngularLock c` across all 5 open cells.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenRecordFactorTwiceBridge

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
open MandelbrotArea.QuadTransferKoebeHiddenHarnackSchottkyCollapseBridge

/-- Helper: Cauchy derivative bound on `closedBall c (R / 4)` from a uniform sup bound on
`closedBall c (3 * R / 8)`. -/
private lemma cauchy_deriv_bound_quarter' {c : ℂ} {R B : ℝ} {f : ℂ → ℂ}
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

/-- Helper: On every `c ∈ M` with `Renorm.InfiniteReturns c`, there exist infinitely many exact
record-closest return indices `i` (`∀ j ≤ i, ‖critical i c‖ ≤ ‖critical j c‖`) with arbitrarily
small `‖critical i c‖`. -/
private lemma frequently_exact_record_return {c : ℂ} (hinf : Renorm.InfiniteReturns c)
    {r : ℝ} (hr : 0 < r) :
    ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ ∀ j ≤ i, ‖critical i c‖ ≤ ‖critical j c‖ := by
  rw [Filter.frequently_atTop]
  intro N
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hmin_pos : 0 < (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun j => ‖critical j c‖) := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun j => ‖critical j c‖)
    rw [hj₀]
    exact norm_pos_iff.mpr (LocalSize.no_zero hna j₀)
  let r₀ := min r ((Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun j => ‖critical j c‖))
  have hr₀ : 0 < r₀ := lt_min hr hmin_pos
  have hrec : ∃ᶠ n : ℕ in atTop, ‖critical n c‖ < r₀ := by
    obtain ⟨_, _, _, _, _, hG⟩ := Gap.guided_samples
    exact (hG c hinf r₀ hr₀).mono fun _ h => h.1
  obtain ⟨n, hn_ge, hn_lt⟩ := (Filter.frequently_atTop.mp hrec) N
  obtain ⟨i, hi_mem, hi_min⟩ :=
    Finset.exists_min_image (Finset.range (n + 1)) (fun j => ‖critical j c‖)
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
  have hi_le_n : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
  have hi_lt_r₀ : ‖critical i c‖ < r₀ :=
    (hi_min n (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans_lt hn_lt
  have hi_ge_N : N ≤ i := by
    by_contra hlt
    push Not at hlt
    have hmemN : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hinf_le : (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        (fun j => ‖critical j c‖) ≤ ‖critical i c‖ :=
      Finset.inf'_le (fun j => ‖critical j c‖) hmemN
    have hlt' : ‖critical i c‖ <
        (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          (fun j => ‖critical j c‖) :=
      hi_lt_r₀.trans_le (min_le_right _ _)
    linarith
  refine ⟨i, hi_ge_N, hi_lt_r₀.trans_le (min_le_left _ _), ?_⟩
  intro j hj
  exact hi_min j (Finset.mem_range.mpr (by omega))

/-- Original Theorem 1 (Cells 4–5 `Periods.hidden` Record-Return `RescaleFactorTerminal` +
Harnack + `SurgeryTwiceRatio`/`Omits` Lock — WITHOUT needing `Guided`, `Matched`, or `¬Ample`):
On every `c ∈ Periods.hidden` with `Renorm.InfiniteReturns c`, for every `B ≥ 1`, there exist
`C ≥ 1` and `R₁ > 0` (`ball c R₁ ⊆ Periods.hidden`, `∀ k, Schottky.clear c R₁ k`) such that:
- at EVERY `B`-record return `i` (`∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖`), there exists
  a holomorphic pullback `Pull c R₁ i Z` with `dist (Z c) c ≤ C * ‖critical i c‖ ^ 2`,
  uniform sup bound `max 2 (‖c‖ + R₁)`, and an analytic `F` omitting `0` and `1` on `ball c R₁`
  with `F x * (Z x - x) = Z x - critical (i + 1) x`, `1 / C ≤ ‖1 - F c‖`, and the
  `Punctures.cost 2 1` Schottky comparability dichotomy on `closedBall c (R₁ / 2)`;
- furthermore, for every `r, ε > 0` and `s ∈ [0, 1)`, infinitely many exact record returns `i`
  with `‖critical i c‖ < r` satisfy uniform Harnack collapse `‖Z t - t‖ < ε` on
  `closedBall c (s * R₁)` and `‖deriv Z t - 1‖ < ε` on `closedBall c (R₁ / 4)`. -/
public theorem hidden_record_return_factor_terminal_harnack_schottky_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hhid : c ∈ Periods.hidden)
    (hclear : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ C R₁ : ℝ, 1 ≤ C ∧ 0 < R₁ ∧
      ball c R₁ ⊆ Periods.hidden ∧
      (∀ k : ℕ, Schottky.clear c R₁ k) ∧
      (∀ i : ℕ, (∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖) →
        ∃ Z : ℂ → ℂ, Pull c R₁ i Z ∧
          dist (Z c) c ≤ C * ‖critical i c‖ ^ 2 ∧
          (∀ t ∈ ball c R₁, ‖Z t‖ ≤ max 2 (‖c‖ + R₁)) ∧
          ∃ F : ℂ → ℂ,
            Punctures.Omits F c R₁ ∧
            Punctures.Omits (fun x => (F x)⁻¹) c R₁ ∧
            (∀ x ∈ ball c R₁, F x * (Z x - x) = Z x - critical (i + 1) x) ∧
            1 / C ≤ ‖1 - F c‖ ∧
            ((∀ x ∈ closedBall c (R₁ / 2),
                ‖Z x - critical (i + 1) x‖ ≤ Punctures.cost 2 1 * ‖Z x - x‖) ∨
             (∀ x ∈ closedBall c (R₁ / 2),
                ‖Z x - x‖ ≤ Punctures.cost 2 1 * ‖Z x - critical (i + 1) x‖))) ∧
      (∀ {r ε s : ℝ}, 0 < r → 0 < ε → 0 ≤ s → s < 1 →
        ∃ᶠ i : ℕ in atTop,
          ‖critical i c‖ < r ∧
          (∀ j ≤ i, ‖critical i c‖ ≤ ‖critical j c‖) ∧
          ∃ Z : ℂ → ℂ, Pull c R₁ i Z ∧
            dist (Z c) c ≤ C * ‖critical i c‖ ^ 2 ∧
            (∀ t ∈ closedBall c (s * R₁), ‖Z t - t‖ < ε) ∧
            (∀ t ∈ closedBall c (R₁ / 4), ‖deriv Z t - 1‖ < ε)) := by
  obtain ⟨C, hC1, hterm⟩ := Rescaling.Span.Factor.terminal hB
  obtain ⟨R₀, hR₀, hcl₀⟩ := hclear
  obtain ⟨r₁, hr₁, hsub⟩ := Metric.isOpen_iff.mp Periods.hidden_open c hhid
  let R₁ := min R₀ r₁
  have hR₁ : 0 < R₁ := lt_min hR₀ hr₁
  have hball_hid : ball c R₁ ⊆ Periods.hidden := (ball_subset_ball (min_le_right R₀ r₁)).trans hsub
  have hcl : ∀ k : ℕ, Schottky.clear c R₁ k :=
    fun k t ht i hi => hcl₀ k t (ball_subset_ball (min_le_left R₀ r₁) ht) i hi
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  have hmain : ∀ i : ℕ, (∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖) →
      ∃ Z : ℂ → ℂ, Pull c R₁ i Z ∧
        dist (Z c) c ≤ C * ‖critical i c‖ ^ 2 ∧
        (∀ t ∈ ball c R₁, ‖Z t‖ ≤ max 2 (‖c‖ + R₁)) ∧
        ∃ F : ℂ → ℂ,
          Punctures.Omits F c R₁ ∧
          Punctures.Omits (fun x => (F x)⁻¹) c R₁ ∧
          (∀ x ∈ ball c R₁, F x * (Z x - x) = Z x - critical (i + 1) x) ∧
          1 / C ≤ ‖1 - F c‖ ∧
          ((∀ x ∈ closedBall c (R₁ / 2),
              ‖Z x - critical (i + 1) x‖ ≤ Punctures.cost 2 1 * ‖Z x - x‖) ∨
           (∀ x ∈ closedBall c (R₁ / 2),
              ‖Z x - x‖ ≤ Punctures.cost 2 1 * ‖Z x - critical (i + 1) x‖)) := by
    intro i hrec
    obtain ⟨z, hz_end, hz_dist⟩ := hterm hna hrec
    obtain ⟨Z, hpull, hZc⟩ := Schottky.moving (hcl i) le_rfl hz_end hR₁
    have hZc_dist : dist (Z c) c ≤ C * ‖critical i c‖ ^ 2 := by rwa [hZc]
    have hZ_bd : ∀ t ∈ ball c R₁, ‖Z t‖ ≤ max 2 (‖c‖ + R₁) := by
      intro t ht
      have hmax := precritical_root_norm_le_max_two_norm (hpull.ends t ht)
      have ht_le : ‖t‖ ≤ ‖c‖ + R₁ := by
        rw [Metric.mem_ball, dist_eq_norm] at ht
        linarith [norm_sub_norm_le t c]
      exact hmax.trans (max_le_max_left 2 ht_le)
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
    have h1mFc : 1 / C ≤ ‖1 - F c‖ := by
      have hmul : (1 - F c) * (Z c - c) = (critical i c) ^ 2 := by
        have hFc := hF_eq c (mem_ball_self hR₁)
        have hcs : critical (i + 1) c = (critical i c) ^ 2 + c := by
          rw [critical_eq (i + 1), Function.iterate_succ_apply', quad, ← critical_eq]
        linear_combination -hFc + hcs
      have hnorm_eq : ‖1 - F c‖ * ‖Z c - c‖ = ‖critical i c‖ ^ 2 := by
        rw [← norm_mul, hmul, norm_pow]
      have hZpos : 0 < ‖Z c - c‖ := norm_pos_iff.mpr hZc_ne
      rw [dist_eq_norm] at hZc_dist
      rw [div_le_iff₀ hC0]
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
    exact ⟨Z, hpull, hZc_dist, hZ_bd, F, hF_omits, hF_inv_omits, hF_eq, h1mFc, hdich⟩
  refine ⟨C, R₁, hC1, hR₁, hball_hid, hcl, hmain, ?_⟩
  intro r ε s hr hε hs0 hs1
  let M₀ : ℝ := max 2 (‖c‖ + R₁)
  let A₁ : ℝ := M₀ + ‖c‖ + R₁ + 1
  let s' : ℝ := max s (3 / 8)
  have hs'0 : 0 ≤ s' := le_trans (by norm_num) (le_max_right s (3 / 8))
  have hs'1 : s' < 1 := max_lt hs1 (by norm_num)
  let ε₁ : ℝ := min ε (ε * (R₁ / 8) / 2)
  have hε₁ : 0 < ε₁ := lt_min hε (by positivity)
  obtain ⟨σ₁, hσ₁, hsmall₁⟩ := Surgery.Terminal.small_value hs'0 hs'1 hε₁ A₁
  let r' : ℝ := min r (Real.sqrt (σ₁ / (2 * C)))
  have hr' : 0 < r' := lt_min hr (Real.sqrt_pos.mpr (by positivity))
  refine (frequently_exact_record_return hinf hr').mono ?_
  rintro i ⟨hcrit_r', hrec1⟩
  have hrecB : ∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖ := fun j hj =>
    (hrec1 j hj).trans (le_mul_of_one_le_left (norm_nonneg _) hB)
  obtain ⟨Z, hpull, hZc_dist, hZ_bd, _⟩ := hmain i hrecB
  have hcrit_sq : C * ‖critical i c‖ ^ 2 < σ₁ := by
    have h1 : ‖critical i c‖ < Real.sqrt (σ₁ / (2 * C)) := hcrit_r'.trans_le (min_le_right _ _)
    have h2 : ‖critical i c‖ ^ 2 < σ₁ / (2 * C) := by
      have hsq := sq_lt_sq'
        (by linarith [norm_nonneg (critical i c), Real.sqrt_nonneg (σ₁ / (2 * C))]) h1
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 : C * ‖critical i c‖ ^ 2 < σ₁ / 2 := by
      have := mul_lt_mul_of_pos_left h2 hC0
      have hsimp : C * (σ₁ / (2 * C)) = σ₁ / 2 := by field_simp
      linarith
    linarith
  have hf₁_ana : AnalyticOnNhd ℂ (fun t => Z t - t) (ball c R₁) :=
    hpull.ana.fun_sub analyticOnNhd_id
  have hf₁_nz : ∀ t ∈ ball c R₁, Z t - t ≠ 0 :=
    fun t ht => sub_ne_zero.mpr (hpull.ne (hcl (i + 1)) (Nat.lt_succ_self i) t ht)
  have hf₁_bd : ∀ t ∈ ball c R₁, ‖Z t - t‖ < A₁ := by
    intro t ht
    have hZ := hZ_bd t ht
    have ht_norm : ‖t‖ ≤ ‖c‖ + R₁ := by
      rw [Metric.mem_ball, dist_eq_norm] at ht
      linarith [norm_sub_norm_le t c]
    have htri : ‖Z t - t‖ ≤ ‖Z t‖ + ‖t‖ := norm_sub_le (Z t) t
    unfold A₁
    linarith
  have hf₁_c : ‖Z c - c‖ < σ₁ := by
    rw [← dist_eq_norm]
    exact hZc_dist.trans_lt hcrit_sq
  have hZ_sub_small : ∀ t ∈ closedBall c (s' * R₁), ‖Z t - t‖ < ε₁ :=
    fun t ht => hsmall₁ (f := fun t => Z t - t) hR₁ hf₁_ana hf₁_nz hf₁_bd hf₁_c ht
  have h38_sub : closedBall c (3 * R₁ / 8) ⊆ closedBall c (s' * R₁) := by
    apply closedBall_subset_closedBall
    have h38 : (3 / 8 : ℝ) ≤ s' := le_max_right s (3 / 8)
    nlinarith
  have hderiv_Z : ∀ t ∈ closedBall c (R₁ / 4), ‖deriv Z t - 1‖ < ε := by
    intro t ht
    have hbd := cauchy_deriv_bound_quarter' hR₁
      (hf₁_ana.mono (ball_subset_ball (by linarith)))
      (fun w hw => (hZ_sub_small w (h38_sub hw)).le) t ht
    have hder : deriv (fun w => Z w - w) t = deriv Z t - 1 := by
      have hda : DifferentiableAt ℂ Z t :=
        (hpull.ana t (closedBall_subset_ball (by linarith) ht)).differentiableAt
      exact (hda.hasDerivAt.fun_sub (hasDerivAt_id' t)).deriv
    rw [hder] at hbd
    have hlt : ε₁ / (R₁ / 8) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hle : ε₁ ≤ ε * (R₁ / 8) / 2 := min_le_right _ _
      linarith [mul_pos hε (show (0 : ℝ) < R₁ / 8 by positivity)]
    exact hbd.trans_lt hlt
  have hs_le : s ≤ s' := le_max_left s (3 / 8)
  exact ⟨hcrit_r'.trans_le (min_le_left _ _), hrec1, Z, hpull, hZc_dist,
    fun t ht => (hZ_sub_small t (closedBall_subset_closedBall (by nlinarith) ht)).trans_le
      (min_le_left _ _),
    hderiv_Z⟩

/-- Original Theorem 2 (Cell 1 `StrictInterior` & All 5 Open Cells — `Surgery.Twice.obstruction`
Crowd-Blowup Lock & `Surgery.Twice.gap` Dyadic `¬Low` Blackout):
On every `c ∉ attracting` with `¬Ample c`, for every `A > 0`, `δ ∈ (0, 1]`, and `q : ℕ`:
1. Eventually for every component `H` with `period H = n` and every `m` with
   `Low c A (n + m)`, `¬Surgery.Twice.Window c H m δ q` — so whenever `m ≤ n`,
   `Cluster.Nearest c n H`, `Schottky.clear c ((1 + δ) * dist c (central H).val) (n - 1)`,
   and `Schottky.clear c (dist c (central H).val / 2) (n + m)`, NO `Finset` of size `≤ q`
   can cover `Surgery.Windows.Covers c (n + m) ((1 + δ) * dist c (central H).val)`.
2. Specialized to Cell 1 (`StrictInteriorMacroscopicWindowPeer c`): along infinitely many active
   macroscopic-window scales `(U k, r k)` with `period (U k) → ∞`, no `Twice.Window c (U k) m δ q`
   can coexist with `Low c A (period (U k) + m)`.
3. From `Surgery.Twice.gap`: there exists `η ∈ (0, 1]` such that eventually whenever
   `Cluster.Nearest c n H` and `I.card ≤ q` with `Surgery.Windows.Covers c n ((1 + δ) * dist c (central H).val) I`,
   there exists `G` with `period G ≤ n`,
   `(1 + η) * dist c (central G).val ≤ (1 + δ) * dist c (central H).val`,
   `Surgery.Twice.Choice c n G η q`, and `∀ i, period G ≤ i → i ≤ 2 * period G → i ≤ n → ¬Low c A i`. -/
public theorem not_ample_twice_window_crowd_blowup_and_gap_blackout
    {c : ℂ} (hna : c ∉ attracting) (hnotA : ¬Ample c)
    {A δ : ℝ} (hA : 0 < A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    (∀ᶠ n : ℕ in atTop, ∀ (H : ↑components) (m : ℕ), period H = n →
      Visits.Low c A (n + m) →
      m ≤ n → Cluster.Nearest c n H →
      Schottky.clear c ((1 + δ) * dist c (central H).val) (n - 1) →
      Schottky.clear c (dist c (central H).val / 2) (n + m) →
      ∀ I : Finset ↑components, I.card ≤ q →
        ¬Surgery.Windows.Covers c (n + m) ((1 + δ) * dist c (central H).val) I) ∧
    (∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      ∀ I : Finset ↑components, I.card ≤ q →
        Surgery.Windows.Covers c n ((1 + δ) * dist c (central H).val) I →
        ∃ G : ↑components, period G ≤ n ∧
          (1 + η) * dist c (central G).val ≤ (1 + δ) * dist c (central H).val ∧
          Surgery.Twice.Choice c n G η q ∧
          ∀ i, period G ≤ i → i ≤ 2 * period G → i ≤ n → ¬Visits.Low c A i) := by
  refine ⟨?_, Surgery.Twice.gap hna hnotA hA hδ0 hδ1 q⟩
  filter_upwards [Surgery.Twice.obstruction hna hnotA hA hδ0 q] with n hn
  intro H m hper hlow hm hnear hinit hcore I hcard hcov
  subst hper
  exact hn H m rfl hlow ⟨hna, hδ0, hδ1, hm, hnear, hinit, hcore, ⟨I, hcard, hcov⟩⟩

/-- Cell 1 specialization of `not_ample_twice_window_crowd_blowup_and_gap_blackout` along the
infinitely many active macroscopic-window scales `(U k, r k)` of `StrictInteriorMacroscopicWindowPeer`. -/
public theorem strictInterior_twice_window_crowd_blowup
    {c : ℂ} (hna : c ∉ attracting) (hnotA : ¬Ample c)
    (hstrict : StrictInteriorMacroscopicWindowPeer c)
    {A δ : ℝ} (hA : 0 < A) (hδ0 : 0 < δ) (q : ℕ) :
    ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
      0 < ε ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      ∃ᶠ k : ℕ in atTop,
        0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
        ∀ m : ℕ, Visits.Low c A (period (U k) + m) → ¬Surgery.Twice.Window c (U k) m δ q := by
  obtain ⟨ε, hε, U, r, _, hr0, hper, hfreq⟩ := hstrict
  have hev := Surgery.Twice.obstruction hna hnotA hA hδ0 q
  have hev_k : ∀ᶠ k : ℕ in atTop,
      ∀ m : ℕ, Visits.Low c A (period (U k) + m) → ¬Surgery.Twice.Window c (U k) m δ q := by
    filter_upwards [hper.eventually hev] with k hk m hlow
    exact hk (U k) m rfl hlow
  refine ⟨ε, U, r, hε, hr0, hper, (hfreq.and_eventually hev_k).mono ?_⟩
  rintro k ⟨⟨hrk, hdist⟩, hno⟩
  exact ⟨hrk, hdist, hno⟩

/-- Original Theorem 3 (All 5 Open Cells — `Surgery.Layer` Automatic Concentration Obstruction &
`Surgery.Angular` No-Equidistribution Obstruction):
Unconditionally on every `c ∉ attracting` with `¬Ample c`:
1. (`Surgery.Layer.obstruction` + `Surgery.Layer.automatic`): for every `C ≥ 1` and `A ≥ 0`,
   eventually at every `Low c C n` and `Cluster.Nearest c n H`, for every `R` satisfying the
   two explicit scale thresholds,
   `A * Layer.ballMass n H (dist c (central H).val) A < Layer.size c n R`.
2. (`Surgery.Angular.obstruction`): for every `C ≥ 1` and `N > 0`, there exists `δ > 0` such that
   at every `Low c C n`, `D ≤ δ`, `D ≤ R`, nonempty `J ⊆ Circuit.near c n D` with
   `64 * N^3 * Energy.costSum c C n R D J ≤ (Layer.mass n J)^2`, and every unit direction `‖x‖ = 1`,
   `Layer.mass n J < 32 * N * Angular.cellMass c n D J N x`. -/
public theorem not_ample_layer_and_angular_obstruction_locks
    {c : ℂ} (hna : c ∉ attracting) (hnotA : ¬Ample c) :
    (∀ {C A : ℝ}, 1 ≤ C → 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
        ∀ R : ℝ, 10 ^ 36 * dist c (central H).val ≤ R →
          10 ^ 18 * dist c (central H).val * Real.log (((n : ℝ) + 1) ^ 3 * C) ≤ R * Crowd.times n H →
          A * Surgery.Layer.ballMass n H (dist c (central H).val) A < Surgery.Layer.size c n R) ∧
    (∀ {C : ℝ} {N : ℕ}, 1 ≤ C → 0 < N →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, Visits.Low c C n → ∀ D : ℝ, D ≤ δ → ∀ R : ℝ, D ≤ R →
        ∀ J : Finset ↑components, J ⊆ Circuit.near c n D → J.Nonempty →
          64 * (N : ℝ) ^ 3 * Surgery.Energy.costSum c C n R D J ≤ (Surgery.Layer.mass n J) ^ 2 →
          ∀ x : ℂ, ‖x‖ = 1 → Surgery.Layer.mass n J < 32 * (N : ℝ) * Surgery.Angular.cellMass c n D J N x) := by
  refine ⟨?_, ?_⟩
  · intro C A hC hA
    filter_upwards [Surgery.Layer.obstruction hna hC hnotA hA] with n hn hlow H hnear R hR1 hR2
    exact hn hlow H hnear R (Surgery.Layer.automatic hna hnear hR1 hR2)
  · intro C N hC hN
    exact Surgery.Angular.obstruction hna hC hnotA hN

/-- Original Theorem 4 (All 5 Open Cells — `Surgery.LocalProduct.obstruction` Witness Lock):
Unconditionally on every `c ∈ exceptional` with `¬Ample c`, for every `δ > 0`, `A > 0`,
there exists `C ≥ 1` such that for every `B > 0`, eventually whenever `‖dyn c (n + 1)‖ ≤ B`
and `δ ≤ Contacts.gain c n`, there exist `i, j` with `Surgery.LocalProduct.Witness c n i j A C`. -/
public theorem not_ample_local_product_witness_lock
    {c : ℂ} (hc : c ∈ exceptional) (hnotA : ¬Ample c)
    {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {B : ℝ}, 0 < B →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∃ i j : ℕ, Surgery.LocalProduct.Witness c n i j A C := by
  obtain ⟨C, hC1, hob⟩ := Surgery.LocalProduct.obstruction hδ hA
  exact ⟨C, hC1, fun hB => hob hc hnotA hB⟩

/-- Bundled Pass 163 record-return `RescaleFactorTerminal` + Harnack + `SurgeryTwiceRatio`/`Omits`
lock on `Periods.hidden` (Cells 4–5). -/
@[expose] public def HiddenRecordFactorLock (c : ℂ) : Prop :=
  ∀ {B : ℝ}, 1 ≤ B →
    ∃ C R₁ : ℝ, 1 ≤ C ∧ 0 < R₁ ∧
      ball c R₁ ⊆ Periods.hidden ∧
      (∀ k : ℕ, Schottky.clear c R₁ k) ∧
      (∀ i : ℕ, (∀ j ≤ i, ‖critical i c‖ ≤ B * ‖critical j c‖) →
        ∃ Z : ℂ → ℂ, Pull c R₁ i Z ∧
          dist (Z c) c ≤ C * ‖critical i c‖ ^ 2 ∧
          (∀ t ∈ ball c R₁, ‖Z t‖ ≤ max 2 (‖c‖ + R₁)) ∧
          ∃ F : ℂ → ℂ,
            Punctures.Omits F c R₁ ∧
            Punctures.Omits (fun x => (F x)⁻¹) c R₁ ∧
            (∀ x ∈ ball c R₁, F x * (Z x - x) = Z x - critical (i + 1) x) ∧
            1 / C ≤ ‖1 - F c‖ ∧
            ((∀ x ∈ closedBall c (R₁ / 2),
                ‖Z x - critical (i + 1) x‖ ≤ Punctures.cost 2 1 * ‖Z x - x‖) ∨
             (∀ x ∈ closedBall c (R₁ / 2),
                ‖Z x - x‖ ≤ Punctures.cost 2 1 * ‖Z x - critical (i + 1) x‖))) ∧
      (∀ {r ε s : ℝ}, 0 < r → 0 < ε → 0 ≤ s → s < 1 →
        ∃ᶠ i : ℕ in atTop,
          ‖critical i c‖ < r ∧
          (∀ j ≤ i, ‖critical i c‖ ≤ ‖critical j c‖) ∧
          ∃ Z : ℂ → ℂ, Pull c R₁ i Z ∧
            dist (Z c) c ≤ C * ‖critical i c‖ ^ 2 ∧
            (∀ t ∈ closedBall c (s * R₁), ‖Z t - t‖ < ε) ∧
            (∀ t ∈ closedBall c (R₁ / 4), ‖deriv Z t - 1‖ < ε))

/-- Bundled Pass 163 `Surgery.Twice` + `Surgery.Layer` + `Surgery.Angular` + `Surgery.LocalProduct`
lock across all 5 open cells. -/
@[expose] public def NotAmpleTwiceLayerAngularLock (c : ℂ) : Prop :=
  (∀ {A δ : ℝ} (q : ℕ), 0 < A → 0 < δ → δ ≤ 1 →
    ∀ᶠ n : ℕ in atTop, ∀ (H : ↑components) (m : ℕ), period H = n →
      Visits.Low c A (n + m) →
      m ≤ n → Cluster.Nearest c n H →
      Schottky.clear c ((1 + δ) * dist c (central H).val) (n - 1) →
      Schottky.clear c (dist c (central H).val / 2) (n + m) →
      ∀ I : Finset ↑components, I.card ≤ q →
        ¬Surgery.Windows.Covers c (n + m) ((1 + δ) * dist c (central H).val) I) ∧
  (∀ {C A : ℝ}, 1 ≤ C → 0 ≤ A →
    ∀ᶠ n : ℕ in atTop, Visits.Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
      ∀ R : ℝ, 10 ^ 36 * dist c (central H).val ≤ R →
        10 ^ 18 * dist c (central H).val * Real.log (((n : ℝ) + 1) ^ 3 * C) ≤ R * Crowd.times n H →
        A * Surgery.Layer.ballMass n H (dist c (central H).val) A < Surgery.Layer.size c n R) ∧
  (∀ {C : ℝ} {N : ℕ}, 1 ≤ C → 0 < N →
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, Visits.Low c C n → ∀ D : ℝ, D ≤ δ → ∀ R : ℝ, D ≤ R →
      ∀ J : Finset ↑components, J ⊆ Circuit.near c n D → J.Nonempty →
        64 * (N : ℝ) ^ 3 * Surgery.Energy.costSum c C n R D J ≤ (Surgery.Layer.mass n J) ^ 2 →
        ∀ x : ℂ, ‖x‖ = 1 → Surgery.Layer.mass n J < 32 * (N : ℝ) * Surgery.Angular.cellMass c n D J N x) ∧
  (∀ {δ A : ℝ}, 0 < δ → 0 < A →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {B : ℝ}, 0 < B →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B → δ ≤ Contacts.gain c n →
        ∃ i j : ℕ, Surgery.LocalProduct.Witness c n i j A C)

private lemma notAmpleTwiceLayerAngularLock_of {c : ℂ} (hinf : Renorm.InfiniteReturns c)
    (hnotA : ¬Ample c) : NotAmpleTwiceLayerAngularLock c := by
  have hc := hinf.exceptional_mem
  have hna := hc.2
  have hLA := not_ample_layer_and_angular_obstruction_locks hna hnotA
  exact ⟨fun q hA hδ0 hδ1 =>
      (not_ample_twice_window_crowd_blowup_and_gap_blackout hna hnotA hA hδ0 hδ1 q).1,
    hLA.1, hLA.2,
    fun hδ hA => not_ample_local_product_witness_lock hc hnotA hδ hA⟩

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction with Pass 163 Record-Return
`RescaleFactorTerminal` + Harnack + `SurgeryTwiceRatio`/`Omits` Lock on Cells 4–5 and
`Surgery.Twice` / `Layer` / `Angular` / `LocalProduct` Obstructions across All 5 Open Cells):
Upgrades Pass 162's `volume_infiniteReturns_eq_zero_iff_fivefold_hidden_harnack_schottky_cells`. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_record_factor_twice_cells :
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c} = 0 ∧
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c} = 0 ∧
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c} = 0 ∧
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
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c} = 0 ∧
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
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_hidden_harnack_schottky_cells]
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c} := by
    ext c; constructor
    · rintro ⟨hinf, hrb, hf, hm, hsb, hth, hzd, hzf, hmg, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma⟩
      exact ⟨hinf, hrb, hf, hm, hsb, hth, hzd, hzf, hmg, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma,
        notAmpleTwiceLayerAngularLock_of hinf hnotA⟩
    · rintro ⟨hinf, hrb, hf, hm, hsb, hth, hzd, hzf, hmg, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma, _⟩
      exact ⟨hinf, hrb, hf, hm, hsb, hth, hzd, hzf, hmg, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma⟩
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c} := by
    ext c; constructor
    · rintro ⟨hinf, hrb, hf, hm, hzd, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma⟩
      exact ⟨hinf, hrb, hf, hm, hzd, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma,
        notAmpleTwiceLayerAngularLock_of hinf hnotA⟩
    · rintro ⟨hinf, hrb, hf, hm, hzd, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma, _⟩
      exact ⟨hinf, hrb, hf, hm, hzd, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma⟩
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
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c} := by
    ext c; constructor
    · rintro ⟨hinf, hrb, hu, hm, hv, hms, hzd, hph, hpm, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma⟩
      exact ⟨hinf, hrb, hu, hm, hv, hms, hzd, hph, hpm, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma,
        notAmpleTwiceLayerAngularLock_of hinf hnotA⟩
    · rintro ⟨hinf, hrb, hu, hm, hv, hms, hzd, hph, hpm, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma, _⟩
      exact ⟨hinf, hrb, hu, hm, hv, hms, hzd, hph, hpm, hnotA, hpp, hsy, hnt, hne, hsh, hse, hma⟩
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c} =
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
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c} := by
    ext c; constructor
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, hhs⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, hhs,
        fun hB => hidden_record_return_factor_terminal_harnack_schottky_lock hinf hhid hcl hB,
        notAmpleTwiceLayerAngularLock_of hinf hnotA⟩
    · rintro ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, hhs, _, _⟩
      exact ⟨hinf, hhid, hfix, hmic, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, hhs⟩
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
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c} =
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
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c} := by
    ext c; constructor
    · rintro ⟨hinf, hhid, hcas, hshl, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, hhs⟩
      exact ⟨hinf, hhid, hcas, hshl, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, hhs,
        fun hB => hidden_record_return_factor_terminal_harnack_schottky_lock hinf hhid hcl hB,
        notAmpleTwiceLayerAngularLock_of hinf hnotA⟩
    · rintro ⟨hinf, hhid, hcas, hshl, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, hhs, _, _⟩
      exact ⟨hinf, hhid, hcas, hshl, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl,
        hnt, hnest, hsh, hsep, hma, hhm, hnf, hhs⟩
  rw [h1, h2, h3, h4, h5]

end
end MandelbrotArea.QuadTransferKoebeHiddenRecordFactorTwiceBridge
