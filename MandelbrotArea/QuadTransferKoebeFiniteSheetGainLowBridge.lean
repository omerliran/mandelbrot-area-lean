module

public import MandelbrotArea.QuadTransferKoebeApproachMarginGainBridge
public import MandelbrotArea.SurgeryFiniteSheetCrowd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 149: `Surgery.FiniteSheet.crowd` at `m = 0` & `m = 1`: Universal `Contacts.gain c (n - 1) → 0`
# Along `Visits.Low`, Unconditional `¬Visits.Low` on Cell 1 Strict-Interior Periods, and Exact-Period
# Center Crowding + `Periods.hidden` All-`n` `Cluster.mass` Blowup

This bridge exploits two vacuous/automatic cases of `Surgery.FiniteSheet.Shield c H m B`
(`m = 0`, where `Earlier c 0 z ↔ False`, and `m = 1`, where `Earlier c 1 z ↔ z = 0` and
`dist (critical (period H) c) c ≤ 4`) together with the `Real.log 2` upper bound on
`Surgery.Crowd.total` across all 5 remaining open cells of `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`:

1. **Universal `m = 0` `FiniteSheet.crowd` Contradiction — `Contacts.gain c (n - 1) → 0` along
   `Visits.Low c A n` (All 5 Cells) & `¬Visits.Low c A (period (U k))` on Cell 1 Strict-Interior Scales:**
   At `m = 0`, `Surgery.FiniteSheet.Shield c H 0 1` holds vacuously, while `FiniteSheet.crowd`
   concludes `∃ i < 0, ...` (`False`). Consequently, on every `c ∈ exceptional` with `¬Ample c`:
   - for every `A ≥ 1` and `δ > 0`, eventually `δ ≤ Contacts.gain c (p - 1) → ¬Visits.Low c A p`;
   - equivalently, along every `Visits.Low c A n` subsequence, `Contacts.gain c (n - 1) → 0`
     on ALL 5 cells (extending Pass 138's `Periods.hidden` gain-vanishing to Cells 1–3 on `Low` times!);
   - on Cell 1 (`StrictInteriorMacroscopicWindowPeer`), every strict-interior scale `period (U k)`
     is eventually NEVER a `Visits.Low c A` time for ANY `A ≥ 1`.

2. **Universal `m = 1` `FiniteSheet.crowd` Unbounded Exact-Period Center Crowding (All 5 Cells):**
   At `m = 1`, `Surgery.FiniteSheet.Shield c H 1 (max 1 (4 / ‖c‖))` holds unconditionally on
   `c ∈ exceptional`. Hence at every `Visits.Low c A (p + 1)` scale with `period H = p`,
   `Cluster.Nearest c (p + 1) H`, and `Schottky.clear c ((1 + δ) * dist c (central H).val) (p - 1)`,
   for every `q : ℕ`, eventually there exist `> q` distinct hyperbolic components `G` of exact
   period `p + 1` whose centers lie inside `ball c ((1 + δ) * dist c (central H).val)`.

3. **`Periods.hidden` All-`n` (No-`Low`) `Cluster.mass` Blowup on `Crowd.window` (Cells 4 & 5):**
   Pairing `Crowd.total c n (dist c (central H).val) (Crowd.window c C n H) ≤ Real.log 2 * Cluster.mass n (Crowd.window c C n H)`
   with Pass 148's unconditional `¬Approach.Profile` proves that on every `c ∈ Periods.hidden`,
   for every `C ≥ 1` and `A ≥ 1`, eventually for ALL `n : ℕ` (no `Visits.Low`!) and every
   `Cluster.Nearest c n H`, `A * (n / period H) < Cluster.mass n (Crowd.window c C n H)`.

4. **Exact 5-Cell Reduction Upgrade:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_approach_margin_gain_cells` so all 5 cells
   carry `Visits.Low c A n → Contacts.gain c (n - 1) → 0`, Cell 1 carries `StrictInterior`
   `¬Visits.Low c A (period (U k))`, and Cells 4–5 carry the all-`n` `Cluster.mass` blowup.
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

namespace MandelbrotArea.QuadTransferKoebeFiniteSheetGainLowBridge
noncomputable section

/-- **Original Theorem 1 (All 5 Cells — `m = 0` `Surgery.FiniteSheet.crowd` Contradiction:
Universal `Contacts.gain c (n - 1) → 0` Along `Visits.Low c A n` & Cell 1 `StrictInterior`
`¬Visits.Low c A (period (U k))`):** -/
public theorem not_ample_fixed_gain_kills_low_and_strictInterior_never_low
    {c : ℂ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c) :
    (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∀ᶠ p : ℕ in atTop, ∀ H : ↑components, period H = p →
        Cluster.Nearest c p H →
        Schottky.clear c ((1 + min δ 1) * dist c (central H).val) (p - 1) →
        ¬Visits.Low c A p) ∧
    (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∀ᶠ p : ℕ in atTop, δ ≤ Contacts.gain c (p - 1) → ¬Visits.Low c A p) ∧
    (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∀ᶠ n : ℕ in atTop, Visits.Low c A n → Contacts.gain c (n - 1) < δ) ∧
    (StrictInteriorMacroscopicWindowPeer c →
      ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
        0 < ε ∧
        Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun k => period (U k)) atTop atTop ∧
        (∃ᶠ k in atTop, 0 < r k ∧ 2 ≤ period (U k) ∧
          dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
          ε ≤ Contacts.gain c (period (U k) - 1)) ∧
        (∀ {A : ℝ}, 1 ≤ A →
          ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            ¬Visits.Low c A (period (U k)))) := by
  have hna : c ∉ attracting := hexc.2
  have hkill_gen : ∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∀ᶠ p : ℕ in atTop, ∀ H : ↑components, period H = p →
        Cluster.Nearest c p H →
        Schottky.clear c ((1 + min δ 1) * dist c (central H).val) (p - 1) →
        ¬Visits.Low c A p := by
    intro A δ hA hδ
    let δ' : ℝ := min δ 1
    have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'1 : δ' ≤ 1 := min_le_right _ _
    have hcr := Surgery.FiniteSheet.crowd hexc hnotA hA (le_refl (1 : ℝ)) hδ'0 hδ'1 0
    filter_upwards [hcr, eventually_ge_atTop 1] with p hp hp1 H hper hnear hclear hlow
    have hsh0 : Surgery.FiniteSheet.Shield c H 0 1 := by
      intro z hz
      rcases hz with ⟨i, hi, _⟩
      exact (Nat.not_lt_zero i hi).elim
    have hlow0 : Visits.Low c A (p + 0) := by simpa using hlow
    have hnear0 : Cluster.Nearest c (p + 0) H := by simpa using hnear
    obtain ⟨i, hi0, _⟩ := hp H 0 hper hlow0 (by omega) hnear0 hsh0
      ((1 + δ') * dist c (central H).val) rfl hclear
    exact Nat.not_lt_zero i hi0
  have hkill_gain : ∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∀ᶠ p : ℕ in atTop, δ ≤ Contacts.gain c (p - 1) → ¬Visits.Low c A p := by
    intro A δ hA hδ
    filter_upwards [hkill_gen hA hδ, eventually_ge_atTop 2] with p hp hp2 hgain hlow
    have hgain_pos : 0 < Contacts.gain c (p - 1) := hδ.trans_le hgain
    obtain ⟨hper_eq, _⟩ := Contacts.gap_at_gain hna hgain_pos
    have hsub1 : p - 1 + 1 = p := by omega
    rw [hsub1] at hper_eq
    have hnear : Cluster.Nearest c p (Contacts.closest c (p - 1)) := by
      simpa [hsub1] using Contacts.closest_spec c (p - 1)
    have hclear_prev : Schottky.clear c (Contacts.proximity c (p - 2)) (p - 1) := by
      have hsub2 : p - 2 + 1 = p - 1 := by omega
      simpa [hsub2] using Contacts.gap_clear c (p - 2)
    have hrad_le : (1 + min δ 1) * dist c (central (Contacts.closest c (p - 1))).val ≤
        Contacts.proximity c (p - 2) := by
      have hprox_pos : 0 < Contacts.proximity c (p - 1) := Contacts.proximity_pos hna (p - 1)
      have hmin_le : min δ 1 ≤ Contacts.gain c (p - 1) := (min_le_left _ _).trans hgain
      have hsub2 : p - 1 - 1 = p - 2 := by omega
      unfold Contacts.gain at hmin_le
      rw [hsub2] at hmin_le
      have h1 : 1 + min δ 1 ≤ Contacts.proximity c (p - 2) / Contacts.proximity c (p - 1) := by
        linarith
      rw [le_div_iff₀ hprox_pos] at h1
      simpa [Contacts.proximity] using h1
    have hclear : Schottky.clear c
        ((1 + min δ 1) * dist c (central (Contacts.closest c (p - 1))).val) (p - 1) :=
      fun t ht i hi => hclear_prev t (ball_subset_ball hrad_le ht) i hi
    exact hp (Contacts.closest c (p - 1)) hper_eq hnear hclear hlow
  refine ⟨hkill_gen, hkill_gain, ?_, ?_⟩
  · intro A δ hA hδ
    filter_upwards [hkill_gain hA hδ] with n hn hlow
    by_contra hge
    push Not at hge
    exact hn hge hlow
  · intro hsi
    obtain ⟨ε, U, r, hε, hwin, hr0, hper, hfreq, _⟩ :=
      strictInteriorMacroscopicWindowPeer_prefixPacking_and_barrier_lock hna hnotA hsi
    refine ⟨ε, U, r, hε, hr0, hper, hfreq, fun {A} hA => ?_⟩
    filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2),
      hper.eventually (hkill_gain hA hε)] with k hwk hpk hkill hrk hdist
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
    have hgain : ε ≤ Contacts.gain c (period (U k) - 1) := by
      unfold Contacts.gain
      have hsub : period (U k) - 1 - 1 = period (U k) - 2 := by omega
      rw [hsub]
      have h1 : (1 + ε) * Contacts.proximity c (period (U k) - 1) ≤ 4 * r k := by
        have hpos1 : 0 < 1 + ε := by linarith
        have hmul : (1 + ε) * dist c (central (U k)).val ≤ 4 * r k := by
          calc (1 + ε) * dist c (central (U k)).val
              ≤ (1 + ε) * ((4 / (1 + ε)) * r k) := mul_le_mul_of_nonneg_left hdist hpos1.le
            _ = 4 * r k := by field_simp [hpos1.ne']
        exact (mul_le_mul_of_nonneg_left hprox_cur hpos1.le).trans hmul
      have h2 : 1 + ε ≤ Contacts.proximity c (period (U k) - 2) /
          Contacts.proximity c (period (U k) - 1) := by
        rw [le_div_iff₀ hprox_pos]
        exact h1.trans hprox_prev
      linarith
    exact hkill hgain

/-- **Original Theorem 2 (All 5 Cells — `m = 1` `Surgery.FiniteSheet.crowd` Unbounded
Exact-Period `p + 1` Center Crowding):**
Because `Surgery.FiniteSheet.Shield c H 1 (max 1 (4 / ‖c‖))` holds unconditionally on
`c ∈ exceptional`, at every `Visits.Low c A (p + 1)` scale with `period H = p`,
`Cluster.Nearest c (p + 1) H`, and `Schottky.clear c ((1 + δ) * dist c (central H).val) (p - 1)`,
there are eventually `> q` distinct hyperbolic components of exact period `p + 1` inside
`ball c ((1 + δ) * dist c (central H).val)`. -/
public theorem not_ample_low_succ_forces_unbounded_exact_period_centers
    {c : ℂ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c)
    {A δ : ℝ} (hA : 1 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ H : ↑components, period H = p →
      Visits.Low c A (p + 1) →
      Cluster.Nearest c (p + 1) H →
      Schottky.clear c ((1 + δ) * dist c (central H).val) (p - 1) →
      ∃ S : Finset (↑components), q < S.card ∧
        ∀ G ∈ S, period G = p + 1 ∧
          (central G).val ∈ ball c ((1 + δ) * dist c (central H).val) := by
  have hna : c ∉ attracting := hexc.2
  have hcM : c ∈ M := hexc.1
  have hc_ne0 : c ≠ 0 := by
    have h0 : critical 0 c ≠ 0 := LocalSize.no_zero hna 0
    simpa [critical] using h0
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne0
  let B : ℝ := max 1 (4 / ‖c‖)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB4 : 4 / ‖c‖ ≤ B := le_max_right _ _
  have hcr := Surgery.FiniteSheet.crowd hexc hnotA hA hB1 hδ0 hδ1 q
  filter_upwards [hcr, eventually_ge_atTop 2] with p hp hp2 H hper hlow hnear hclear
  have hsh1 : Surgery.FiniteSheet.Shield c H 1 B := by
    intro z hz
    rcases hz with ⟨i, hi1, hzero⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Function.iterate_zero, id_eq] at hzero
    subst hzero
    have hdist0 : dist (0 : ℂ) c = ‖c‖ := by simp [dist_eq_norm]
    rw [hdist0]
    have hcrit_le : ‖critical (period H) c‖ ≤ 2 := critical_bound hcM (period H)
    have hc_le : ‖c‖ ≤ 2 := by simpa [critical] using critical_bound hcM 0
    have htri : dist (critical (period H) c) c ≤ 4 := by
      rw [dist_eq_norm]
      have h1 := norm_sub_le (critical (period H) c) c
      linarith
    have h4le : 4 ≤ B * ‖c‖ := (div_le_iff₀ hc_pos).mp hB4
    exact htri.trans h4le
  obtain ⟨i, hi1, g, _, hnsites, hexact⟩ :=
    hp H 1 hper hlow (by omega) hnear hsh1 ((1 + δ) * dist c (central H).val) rfl hclear
  have hi0 : i = 0 := by omega
  subst hi0
  let R : ℝ := (1 + δ) * dist c (central H).val
  let S : Finset (↑components) :=
    (Cluster.cutoff (p + 1)).filter fun G =>
      period G = p + 1 ∧ (central G).val ∈ ball c R ∧ critical p (central G).val = g (central G).val
  have hS_sub : ∀ G ∈ S, period G = p + 1 ∧ (central G).val ∈ ball c R := by
    intro G hG
    have hmem := (Finset.mem_filter.mp hG).2
    exact ⟨hmem.1, hmem.2.1⟩
  let I : Finset ℂ := S.image (fun G => (central G).val)
  have hI_cover : ∀ z ∈ ball c R, critical p z = g z → z ∈ I := by
    intro z hz hgz
    obtain ⟨G, hGp, hGz⟩ := hexact z hz hgz
    refine Finset.mem_image.mpr ⟨G, ?_, hGz⟩
    rw [Finset.mem_filter]
    refine ⟨Cluster.mem_cutoff.mpr (by omega), hGp, ?_, ?_⟩
    · rwa [hGz]
    · rwa [hGz]
  have hq_lt_I : q < I.card := by
    by_contra hle
    push Not at hle
    exact hnsites ⟨I, hle, hI_cover⟩
  have hI_le_S : I.card ≤ S.card := Finset.card_image_le
  exact ⟨S, lt_of_lt_of_le hq_lt_I hI_le_S, hS_sub⟩

/-- **Original Theorem 3 (Cells 4 & 5 — Pointwise All-`n` (No-`Low`) `Cluster.mass` Blowup
on `Surgery.Crowd.window` Across ALL of `Periods.hidden`):** -/
public theorem hidden_unconditional_all_n_crowd_window_cluster_mass_blowup
    {c : ℂ} (hh : c ∈ Periods.hidden) {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      A * ((n / period H : ℕ) : ℝ) < (Cluster.mass n (Surgery.Crowd.window c C n H) : ℝ) := by
  have hA' : 1 ≤ A := hA
  have hblow := (hidden_kills_approach_profile_and_forces_unconditional_crowd_total_blowup hh hC hA').2
  filter_upwards [hblow] with n hn H hnear
  have htot_gt := hn H hnear
  have htot_le : Surgery.Crowd.total c n (dist c (central H).val) (Surgery.Crowd.window c C n H) ≤
      Real.log 2 * (Cluster.mass n (Surgery.Crowd.window c C n H) : ℝ) := by
    unfold Surgery.Crowd.total Cluster.mass
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun G hG => ?_
    have hGp : period G ≤ n := (Surgery.Circuit.mem_near.mp hG).1
    have hdist_le : dist c (central H).val ≤ dist c (central G).val := hnear.2 G hGp
    have hna : c ∉ attracting := fun hatt => hh.2 (subset_closure hatt)
    have hdistG_pos : 0 < dist c (central G).val := center_dist_pos hna G
    have hdiv_le : dist c (central H).val / dist c (central G).val ≤ 1 :=
      (div_le_one hdistG_pos).mpr hdist_le
    have hlog_le : Real.log (1 + dist c (central H).val / dist c (central G).val) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith)
    unfold Surgery.Crowd.charge Surgery.Crowd.times
    have hmul := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg (n / period G))
    linarith
  have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hmass_nn : 0 ≤ (Cluster.mass n (Surgery.Crowd.window c C n H) : ℝ) := Nat.cast_nonneg _
  have hlog_le_mass : Real.log 2 * (Cluster.mass n (Surgery.Crowd.window c C n H) : ℝ) ≤
      (Cluster.mass n (Surgery.Crowd.window c C n H) : ℝ) := by
    nlinarith
  unfold Surgery.Crowd.times at htot_gt
  linarith

/-- **Original Theorem 4 (Exact 5-Cell Reduction Upgrade):**
Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_approach_margin_gain_cells` so that:
- ALL 5 cells carry `Visits.Low c A n → Contacts.gain c (n - 1) → 0`;
- Cell 1 additionally carries `StrictInterior` `¬Visits.Low c A (period (U k))` for all `A ≥ 1`;
- Cells 4–5 additionally carry the all-`n` (no-`Low`) `Cluster.mass n (Crowd.window c C n H)` blowup. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_finiteSheet_gain_low_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
          ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B) ∧
        (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Visits.Low c A n → Contacts.gain c (n - 1) < δ) ∧
        (StrictInteriorMacroscopicWindowPeer c →
          ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
            0 < ε ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto (fun k => period (U k)) atTop atTop ∧
            (∃ᶠ k in atTop, 0 < r k ∧ 2 ≤ period (U k) ∧
              dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
              ε ≤ Contacts.gain c (period (U k) - 1)) ∧
            (∀ {A : ℝ}, 1 ≤ A → ∀ᶠ k in atTop, 0 < r k →
              dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
                ¬Visits.Low c A (period (U k))))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Visits.Low c A n → Contacts.gain c (n - 1) < δ)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Visits.Low c A n → Contacts.gain c (n - 1) < δ)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {C A : ℝ}, 1 ≤ C → 1 ≤ A →
          ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
            A * ((n / period H : ℕ) : ℝ) <
              (Cluster.mass n (Surgery.Crowd.window c C n H) : ℝ))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {C A : ℝ}, 1 ≤ C → 1 ≤ A →
          ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
            A * ((n / period H : ℕ) : ℝ) <
              (Cluster.mass n (Surgery.Crowd.window c C n H) : ℝ))} = 0 := by
  have hbase := volume_infiniteReturns_eq_zero_iff_fivefold_approach_margin_gain_cells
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
      rcases hc with ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, hdyn, hsh, _, _⟩
      have hres := not_ample_fixed_gain_kills_low_and_strictInterior_never_low hinf.exceptional_mem hnotA
      exact ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, hdyn, hsh,
        fun hA hδ => hres.2.2.1 hA hδ, hres.2.2.2⟩
    · refine measure_mono_null (fun c hc => ?_) h2
      rcases hc with ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, _, _⟩
      have hres := not_ample_fixed_gain_kills_low_and_strictInterior_never_low hinf.exceptional_mem hnotA
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, fun hA hδ => hres.2.2.1 hA hδ⟩
    · refine measure_mono_null (fun c hc => ?_) h3
      rcases hc with ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA, _, _⟩
      have hres := not_ample_fixed_gain_kills_low_and_strictInterior_never_low hinf.exceptional_mem hnotA
      exact ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA,
        fun hA hδ => hres.2.2.1 hA hδ⟩
    · refine measure_mono_null (fun c hc => ?_) h4
      rcases hc with ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, _⟩
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne,
        fun hC hA => hidden_unconditional_all_n_crowd_window_cluster_mass_blowup hh hC hA⟩
    · refine measure_mono_null (fun c hc => ?_) h5
      rcases hc with ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne, _⟩
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne,
        fun hC hA => hidden_unconditional_all_n_crowd_window_cluster_mass_blowup hh hC hA⟩

end
end MandelbrotArea.QuadTransferKoebeFiniteSheetGainLowBridge
