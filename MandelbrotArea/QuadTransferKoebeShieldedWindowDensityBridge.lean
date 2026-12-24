module

public import MandelbrotArea.QuadTransferKoebeCrowdClusterPrefixBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 147: Unconditional `¬Gap.Shielded` at Fixed-Gain Scales, Macroscopic `Barrier.roots`
# Outer Exclusion, and Universal `ZeroAttractingDensity` `ℓ²` Vanishing on `near` / `Crowd.window`

This bridge establishes four unconditional, non-vacuous geometric/dynamical obstructions
across the 5 remaining open cells of `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`:

1. **Universal `¬Gap.Shielded` & Dynamical-Zero Accumulation at Fixed-Gain Scales (All 5 Cells,
   directly biting on Cell 1 `StrictInteriorMacroscopicWindowPeer`):**
   Taking `i = m - 1`, `j = 0`, `A = 1` in `Surgery.PrefixPacking.obstruction` exploits
   `dyn c 0 = 1` to kill `Gap.Shielded c (m - 1) B` unconditionally for every `B ≥ 1` at
   every sufficiently large fixed-gain scale `δ ≤ Contacts.gain c m` on every
   `c ∉ attracting ∧ ¬Ample c`. Consequently, `Rescaling.Guided c n (m - 1) L η` is killed
   at all such scales, `Surgery.PrefixPacking.Protected c i j B` is killed at every
   `Visits.Low c C m` scale with `η ≤ ‖dyn c (i + 1)‖`, and on every
   `StrictInteriorMacroscopicWindowPeer c` (with `c ∈ M`), dynamical preimages of `0`
   accumulate on `c` at rate `o(‖critical (period (U k) - 2) c‖²)` (in particular,
   `∀ ρ > 0, ∃ q ≥ 1, ∃ y, (quad c)^[q] y = 0 ∧ dist y c < ρ`).

2. **Cell 1 (`MacroscopicWindowPeer`) `Surgery.Barrier.roots` Outer Exclusion & Nonemptiness:**
   At every macroscopic window scale `(U k, r k)` with `dist c (central (U k)).val < 4 * r k`,
   every `V ∈ Surgery.Barrier.roots c (period (U k) - 1) B` satisfies
   `period V < period (U k)`, `8 * r k ≤ dist (central (U k)).val (central V).val`, and
   `4 * r k ≤ dist c (central V).val`. Combined with `Surgery.Barrier.obstruction`, whenever
   `‖dyn c (period (U k) - 1)‖ < B`, `Surgery.Barrier.roots c (period (U k) - 1) B` is
   nonempty (all roots lying outside `ball c (4 * r k)` and `ball (central (U k)).val (8 * r k)`).

3. **Universal `ZeroAttractingDensity` `ℓ²` Koebe Vanishing on `Circuit.near` & `Crowd.window`
   (All 5 Cells, and Uniform-in-`n` Shell Vanishing on Cell 3 `MultiScaleShellCrowd`):**
   For every `c ∉ attracting` with `ZeroAttractingDensity c`, every `n : ℕ` and `R > 0`,
   `∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 ≤ 64 * (volume.real (attracting ∩ ball c (2 * R)) / (π * (2 * R) ^ 2))`.
   Hence the normalized `ℓ²` Koebe sum over `Surgery.Circuit.near c n R` (and over
   `Surgery.Crowd.window c C n H` whenever its radius is `< δ`) vanishes uniformly in `n`
   as `R → 0`, and on Cell 3 (`MultiScaleShellCrowd`) vanishes uniformly in `n` at the
   geometric shell scales `3 * r₀ * 16⁻ᵏ`.

4. **Exact 5-Cell Reduction Upgrade:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_crowd_cluster_prefix_cells` so that
   all 5 cells carry `ZeroAttractingDensity c`, universal `¬Gap.Shielded` at fixed-gain scales,
   and universal `Circuit.near` / `Crowd.window` `ℓ²` Koebe-density vanishing, while Cell 1
   also carries `StrictInterior` dynamical-zero accumulation and `MacroscopicWindowPeer`
   `8 * r k` / `4 * r k` `Barrier.roots` outer exclusion.
-/

open scoped Topology Real ENNReal Classical
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Univalent
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm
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

namespace MandelbrotArea.QuadTransferKoebeShieldedWindowDensityBridge
noncomputable section

private lemma proximity_prev_ge_of_clear'
    {c : ℂ} {R : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hcl : Schottky.clear c R n) :
    R ≤ Contacts.proximity c (n - 1) := by
  by_contra hlt
  push Not at hlt
  have hspec := (Contacts.closest_spec c (n - 1)).1
  have hG_per : period (Contacts.closest c (n - 1)) ≤ n := by omega
  have hG_in : (central (Contacts.closest c (n - 1))).val ∈ ball c R := by
    rw [Metric.mem_ball, dist_comm]
    exact hlt
  have hG_pos : 0 < period (Contacts.closest c (n - 1)) := period_pos _
  exact hcl (central (Contacts.closest c (n - 1))).val hG_in
    (period (Contacts.closest c (n - 1)) - 1) (by omega) (central_hit _).hit

/-- **Original Theorem 1 (All 5 Cells — Universal `¬Gap.Shielded`, `¬Guided`, and
`Visits.Low` `¬Protected` at Fixed-Gain Scales):** -/
public theorem not_ample_gain_kills_shielded_and_forces_dynamical_zero_accumulation
    {c : ℂ} (hna : c ∉ attracting) (hnotA : ¬Ample c) :
    (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
      ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B) ∧
    (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
      ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m →
        ∃ q ≤ m - 1, ∃ y : ℂ, (quad c)^[q] y = 0 ∧ B * dist y c < ‖critical (m - 1) c‖ ^ 2) ∧
    (∀ {δ L η : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m →
        ∀ n : ℕ, ¬Gap.Guided c n (m - 1) L η) ∧
    (∀ {δ C B η : ℝ}, 0 < δ → 1 ≤ C → 1 ≤ B → 0 < η →
      ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → Visits.Low c C m →
        ∀ i j : ℕ, i + 1 + j = m → η ≤ ‖dyn c (i + 1)‖ →
          ¬Surgery.PrefixPacking.Protected c i j B) := by
  have hkill_shielded : ∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
      ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B := by
    intro δ B hδ hB
    have hobs := Surgery.PrefixPacking.obstruction hna hnotA hδ hB (le_refl (1 : ℝ))
    filter_upwards [hobs, eventually_ge_atTop 1] with m hm hm1 hgain hsh
    have hprot : Surgery.PrefixPacking.Protected c (m - 1) 0 B := by
      intro y hy
      rw [max_eq_left (Nat.zero_le _)] at hy
      rcases hy with ⟨q, hq, hzero⟩
      exact hsh q hq y hzero
    have hsplit : (m - 1) + 1 + 0 = m := by omega
    obtain ⟨l, hl0, hlt⟩ := hm hgain (m - 1) 0 hsplit hprot
    have hl : l = 0 := Nat.le_zero.mp hl0
    subst hl
    have hdyn0 : ‖dyn c 0‖ = 1 := by
      change ‖(orbit c c 0).2‖ = 1
      simp [orbit]
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq, hdyn0, one_mul, mul_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hkill_shielded, ?_, ?_, ?_⟩
  · intro δ B hδ hB
    filter_upwards [hkill_shielded hδ hB] with m hm hgain
    have hns := hm hgain
    unfold Gap.Shielded at hns
    push Not at hns
    exact hns
  · intro δ L η hδ
    let B : ℝ := max 1 (4 * stretch (1 - η) ^ 2)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB2 : 4 * stretch (1 - η) ^ 2 ≤ B := le_max_right _ _
    filter_upwards [hkill_shielded hδ hB1] with m hm hgain n hguid
    have hsh0 := hguid.shielded
    have hshB : Gap.Shielded c (m - 1) B := by
      intro q hq x hx
      exact (hsh0 q hq x hx).trans (mul_le_mul_of_nonneg_right hB2 dist_nonneg)
    exact hm hgain hshB
  · intro δ C B η hδ hC hB hη
    let A : ℝ := max 1 (C / η)
    have hA1 : 1 ≤ A := le_max_left _ _
    have hA2 : C / η ≤ A := le_max_right _ _
    have hfast := Surgery.PrefixPacking.fast hna hnotA hδ hB hA1
    filter_upwards [hfast] with m hm hgain hlow i j hij hdyn hprot
    have hlow' : Visits.Low c C (i + 1 + j) := by rwa [hij]
    have hflat0 := Surgery.ShiftBridge.low_flat hlow' hη hdyn
    have hflatA : Surgery.ShiftBridge.Flat c i j A := by
      intro l hl
      exact (hflat0 l hl).trans (mul_le_mul_of_nonneg_right hA2 (norm_nonneg _))
    exact hm hgain i j hij hprot hflatA

/-- **Original Theorem 2 (Cell 1 — `MacroscopicWindowPeer` `Surgery.Barrier.roots`
Outer Exclusion & Nonemptiness, plus `StrictInterior` `¬Shielded` & Dynamical-Zero Accumulation):** -/
public theorem macroscopicWindowPeer_barrier_roots_and_strictInterior_zero_accumulation
    {c : ℂ} (hna : c ∉ attracting) (hnotA : ¬Ample c) (hmac : MacroscopicWindowPeer c) :
    (∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val < 4 * r k) ∧
      (∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val < 4 * r k →
        ∀ {B : ℝ} (V : ↑components), V ∈ Surgery.Barrier.roots c (period (U k) - 1) B →
          period V < period (U k) ∧
          8 * r k ≤ dist (central (U k)).val (central V).val ∧
          4 * r k ≤ dist c (central V).val) ∧
      (∀ {t B : ℝ}, 0 < t → 0 < B →
        ∀ᶠ k in atTop, ‖dyn c (period (U k) - 1)‖ < B →
          (Surgery.Barrier.roots c (period (U k) - 1) B).Nonempty ∧
          t * Real.log (B / ‖dyn c (period (U k) - 1)‖) ≤
            2 * Surgery.Barrier.total c (period (U k) - 1) B)) ∧
    (StrictInteriorMacroscopicWindowPeer c → c ∈ M →
      (∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
        0 < ε ∧
        Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun k => period (U k)) atTop atTop ∧
        (∃ᶠ k in atTop, 0 < r k ∧ 2 ≤ period (U k) ∧
          dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
          ε ≤ Contacts.gain c (period (U k) - 1)) ∧
        (∀ {B : ℝ}, 1 ≤ B →
          ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            ¬Gap.Shielded c (period (U k) - 2) B ∧
            ∃ q ≤ period (U k) - 2, ∃ y : ℂ,
              (quad c)^[q] y = 0 ∧ B * dist y c < ‖critical (period (U k) - 2) c‖ ^ 2)) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ q : ℕ, 1 ≤ q ∧ ∃ y : ℂ, (quad c)^[q] y = 0 ∧ dist y c < ρ)) := by
  have hsh_all := not_ample_gain_kills_shielded_and_forces_dynamical_zero_accumulation hna hnotA
  constructor
  · rcases hmac with ⟨U, r, hwin, hr0, hper, hfreq⟩
    refine ⟨U, r, hwin, hr0, hper, hfreq, ?_, ?_⟩
    · filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2)] with k hwk hpk hrk hdist B V hV
      have hmem := Surgery.Barrier.mem_roots.mp hV
      have hpV_le : period V ≤ period (U k) - 1 := hmem.1
      have hpV_lt : period V < period (U k) := by omega
      have h8 : 8 * r k ≤ dist (central (U k)).val (central V).val := by
        by_contra hlt
        push Not at hlt
        have hball : (central V).val ∈ ball (central (U k)).val (8 * r k) := by
          rw [Metric.mem_ball, dist_comm]
          exact hlt
        have hnonzero := hwk.free (central V).val hball (period V - 1) (by omega)
        exact hnonzero (central_hit V).hit
      have h4 : 4 * r k ≤ dist c (central V).val := by
        have htri := dist_triangle (central (U k)).val c (central V).val
        rw [dist_comm (central (U k)).val c] at htri
        linarith
      exact ⟨hpV_lt, h8, h4⟩
    · intro t B ht hB
      have hbar := Surgery.Barrier.obstruction hna hnotA ht hB
      have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop :=
        (tendsto_sub_atTop_nat 1).comp hper
      filter_upwards [hper_sub.eventually hbar] with k hk hdyn
      have hle := hk hdyn
      have hdyn_pos : 0 < ‖dyn c (period (U k) - 1)‖ :=
        norm_pos_iff.mpr (no_short_of_out hna (period (U k) - 1)).nonzero
      have hlog_pos : 0 < Real.log (B / ‖dyn c (period (U k) - 1)‖) :=
        Real.log_pos ((one_lt_div hdyn_pos).mpr hdyn)
      have htot_pos : 0 < Surgery.Barrier.total c (period (U k) - 1) B := by
        have hmul : 0 < t * Real.log (B / ‖dyn c (period (U k) - 1)‖) := mul_pos ht hlog_pos
        linarith
      have hne : (Surgery.Barrier.roots c (period (U k) - 1) B).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hzero : Surgery.Barrier.total c (period (U k) - 1) B = 0 := by
          unfold Surgery.Barrier.total
          rw [hempty, Finset.sum_empty]
        linarith
      exact ⟨hne, hle⟩
  · intro hsi hcM
    obtain ⟨ε, U, r, hε, hwin, hr0, hper, hfreq, _⟩ :=
      strictInteriorMacroscopicWindowPeer_prefixPacking_and_barrier_lock hna hnotA hsi
    have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop :=
      (tendsto_sub_atTop_nat 1).comp hper
    have hsi_lock :
        ∀ {B : ℝ}, 1 ≤ B →
          ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            ¬Gap.Shielded c (period (U k) - 2) B ∧
            ∃ q ≤ period (U k) - 2, ∃ y : ℂ,
              (quad c)^[q] y = 0 ∧ B * dist y c < ‖critical (period (U k) - 2) c‖ ^ 2 := by
      intro B hB
      filter_upwards [hwin, hper.eventually (eventually_ge_atTop 2),
        hper_sub.eventually (hsh_all.1 hε hB),
        hper_sub.eventually (hsh_all.2.1 hε hB)] with k hwk hpk hns hex hrk hdist
      have hclear : Schottky.clear c (4 * r k) (period (U k) - 1) := by
        intro t ht i hi
        have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
          rw [Metric.mem_ball] at ht ⊢
          have htri := dist_triangle t c (central (U k)).val
          have h4lt : dist c (central (U k)).val < 4 * r k := by
            have hlt1 : 4 / (1 + ε) < 4 := by
              rw [div_lt_iff₀ (by linarith : 0 < 1 + ε)]
              linarith
            exact hdist.trans_lt (mul_lt_mul_of_pos_right hlt1 hrk)
          linarith
        exact hwk.free t ht_in i hi
      have hprox_prev : 4 * r k ≤ Contacts.proximity c (period (U k) - 2) := by
        have hsub : period (U k) - 1 - 1 = period (U k) - 2 := by omega
        rw [← hsub]
        exact proximity_prev_ge_of_clear' (by omega) hclear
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
          have hmul : (1 + ε) * dist c (central (U k)).val ≤ 4 * r k := by
            have hpos1 : 0 < 1 + ε := by linarith
            calc (1 + ε) * dist c (central (U k)).val
                ≤ (1 + ε) * ((4 / (1 + ε)) * r k) :=
                  mul_le_mul_of_nonneg_left hdist hpos1.le
              _ = 4 * r k := by field_simp [hpos1.ne']
          exact (mul_le_mul_of_nonneg_left hprox_cur (by linarith)).trans hmul
        have h2 : 1 + ε ≤ Contacts.proximity c (period (U k) - 2) /
            Contacts.proximity c (period (U k) - 1) := by
          rw [le_div_iff₀ hprox_pos]
          exact h1.trans hprox_prev
        linarith
      have hsub2 : period (U k) - 1 - 1 = period (U k) - 2 := by omega
      rw [hsub2] at hns hex
      exact ⟨hns hgain, hex hgain⟩
    refine ⟨⟨ε, U, r, hε, hr0, hper, hfreq, hsi_lock⟩, ?_⟩
    intro ρ hρ
    have hc_ne0 : c ≠ 0 := by
      have h0 : critical 0 c ≠ 0 := LocalSize.no_zero hna 0
      simpa [critical] using h0
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne0
    let B : ℝ := max 1 (max (4 / ρ + 1) (4 / ‖c‖ + 1))
    have hB1 : 1 ≤ B := le_max_left _ _
    have hBρ : 4 / ρ < B := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    have hBc : 4 / ‖c‖ < B := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨k, ⟨hrk, hpk, hdist, _⟩, hlock⟩ :=
      (hfreq.and_eventually (hsi_lock hB1)).exists
    obtain ⟨_, q, hqle, y, hy0, hyB⟩ := hlock hrk hdist
    have hcrit_le : ‖critical (period (U k) - 2) c‖ ≤ 2 :=
      critical_bound hcM (period (U k) - 2)
    have hcrit_sq : ‖critical (period (U k) - 2) c‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (critical (period (U k) - 2) c)]
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    have hdist_lt_ρ : dist y c < ρ := by
      have h1 : B * dist y c < 4 := hyB.trans_le hcrit_sq
      have h2 : 4 < B * ρ := by
        rw [div_lt_iff₀ hρ] at hBρ
        linarith
      nlinarith
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have hqeq : q = 0 := by omega
      subst hqeq
      simp only [Function.iterate_zero, id_eq] at hy0
      subst hy0
      have hd : dist (0 : ℂ) c = ‖c‖ := by simp [dist_eq_norm]
      rw [hd] at hyB
      have h1 : B * ‖c‖ < 4 := hyB.trans_le hcrit_sq
      have h2 : 4 < B * ‖c‖ := by
        rw [div_lt_iff₀ hc_pos] at hBc
        linarith
      linarith
    exact ⟨q, hq_pos, y, hy0, hdist_lt_ρ⟩

/-- **Original Theorem 3 (All 5 Cells — Universal `ZeroAttractingDensity` `ℓ²` Koebe Vanishing
on `Surgery.Circuit.near` & `Surgery.Crowd.window`, plus Cell 3 Uniform-in-`n` Shell Vanishing):** -/
public theorem zeroAttractingDensity_near_and_crowd_window_l2_vanishing
    {c : ℂ} (hna : c ∉ attracting) (hzd : ZeroAttractingDensity c) :
    (∀ (n : ℕ) {R : ℝ}, 0 < R →
      (∀ G ∈ Surgery.Circuit.near c n R,
        1 / (4 * jac G) ≤ dist c (central G).val ∧
        ball (central G).val (1 / (4 * jac G)) ⊆ attracting ∩ ball c (2 * R)) ∧
      ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 ≤
        64 * (volume.real (attracting ∩ ball c (2 * R)) / (π * (2 * R) ^ 2))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) {R : ℝ}, 0 < R → R < δ →
        ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) {C : ℝ} (H : ↑components),
        2 * (Surgery.Crowd.width C n H * dist c (central H).val) < δ →
          ∑ G ∈ Surgery.Crowd.window c C n H,
            (1 / (2 * (Surgery.Crowd.width C n H * dist c (central H).val) * jac G)) ^ 2 < ε) ∧
    (MultiScaleShellCrowd c →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ε : ℝ, 0 < ε →
        ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
          ∑ G ∈ Surgery.Circuit.near c n (3 * (r₀ * ((16 : ℝ)⁻¹) ^ k)),
            (1 / (3 * (r₀ * ((16 : ℝ)⁻¹) ^ k) * jac G)) ^ 2 < ε) := by
  have hquant : ∀ (n : ℕ) {R : ℝ}, 0 < R →
      (∀ G ∈ Surgery.Circuit.near c n R,
        1 / (4 * jac G) ≤ dist c (central G).val ∧
        ball (central G).val (1 / (4 * jac G)) ⊆ attracting ∩ ball c (2 * R)) ∧
      ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 ≤
        64 * (volume.real (attracting ∩ ball c (2 * R)) / (π * (2 * R) ^ 2)) := by
    intro n R hR
    have hsub_all : ∀ G ∈ Surgery.Circuit.near c n R,
        1 / (4 * jac G) ≤ dist c (central G).val ∧
        ball (central G).val (1 / (4 * jac G)) ⊆ attracting ∩ ball c (2 * R) := by
      intro G hG
      have hGdist : dist c (central G).val ≤ R := (Surgery.Circuit.mem_near.mp hG).2
      have hballG : ball (central G).val (1 / (4 * jac G)) ⊆ G.val := (center_estimate G).1
      have hball_attr : ball (central G).val (1 / (4 * jac G)) ⊆ attracting := by
        intro z hz
        rw [← components_cover]
        exact Set.mem_iUnion.mpr ⟨G, hballG hz⟩
      have hrad_le : 1 / (4 * jac G) ≤ dist c (central G).val := by
        by_contra hlt
        push Not at hlt
        exact hna (hball_attr (Metric.mem_ball.mpr hlt))
      refine ⟨hrad_le, fun z hz => ⟨hball_attr hz, ?_⟩⟩
      rw [Metric.mem_ball, dist_comm]
      have htri := dist_triangle c (central G).val z
      have hz' : dist (central G).val z < 1 / (4 * jac G) := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hz
      linarith
    refine ⟨hsub_all, ?_⟩
    have hpair : (Surgery.Circuit.near c n R : Set ↑components).PairwiseDisjoint
        (fun G : ↑components => ball (central G).val (1 / (4 * jac G))) := by
      intro G₁ _ G₂ _ hne
      have hdisj : Disjoint G₁.val G₂.val :=
        components_disjoint G₁.property G₂.property (fun e => hne (Subtype.ext e))
      exact hdisj.mono (center_estimate G₁).1 (center_estimate G₂).1
    have hvol_sum_le :
        ∑ G ∈ Surgery.Circuit.near c n R,
          volume.real (ball (central G).val (1 / (4 * jac G))) ≤
            volume.real (attracting ∩ ball c (2 * R)) := by
      have hU_sub : (⋃ G ∈ Surgery.Circuit.near c n R,
          ball (central G).val (1 / (4 * jac G))) ⊆ attracting ∩ ball c (2 * R) := by
        intro z hz
        simp only [Set.mem_iUnion, exists_prop] at hz
        obtain ⟨G, hG, hzG⟩ := hz
        exact (hsub_all G hG).2 hzG
      have hfin_target : volume (attracting ∩ ball c (2 * R)) ≠ ⊤ :=
        ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
      have hfin_G : ∀ G ∈ Surgery.Circuit.near c n R,
          volume (ball (central G).val (1 / (4 * jac G))) ≠ ⊤ :=
        fun _ _ => measure_ball_lt_top.ne
      have henn : ∑ G ∈ Surgery.Circuit.near c n R,
          volume (ball (central G).val (1 / (4 * jac G))) ≤
            volume (attracting ∩ ball c (2 * R)) := by
        rw [← measure_biUnion_finset hpair (fun _ _ => measurableSet_ball)]
        exact measure_mono hU_sub
      have hreal := ENNReal.toReal_mono hfin_target henn
      rw [ENNReal.toReal_sum hfin_G] at hreal
      simpa [measureReal_def] using hreal
    have hvol_each : ∀ G : ↑components,
        volume.real (ball (central G).val (1 / (4 * jac G))) =
          (π / 16) * (1 / jac G) ^ 2 := by
      intro G
      have hjac : 0 < jac G := jac_pos G
      have hrad_nn : 0 ≤ 1 / (4 * jac G) := by positivity
      rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hrad_nn, ENNReal.coe_toReal, NNReal.coe_real_pi]
      field_simp [hjac.ne']
      ring
    have hsum_eq : ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 =
        (16 / (π * R ^ 2)) *
          ∑ G ∈ Surgery.Circuit.near c n R,
            volume.real (ball (central G).val (1 / (4 * jac G))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [hvol_each G]
      have hjac : 0 < jac G := jac_pos G
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      field_simp [hR.ne', hjac.ne', hpi]
    rw [hsum_eq]
    have hfac_eq : 64 * (volume.real (attracting ∩ ball c (2 * R)) / (π * (2 * R) ^ 2)) =
        (16 / (π * R ^ 2)) * volume.real (attracting ∩ ball c (2 * R)) := by
      have hpi : π ≠ 0 := Real.pi_pos.ne'
      field_simp [hR.ne', hpi]
      ring
    rw [hfac_eq]
    exact mul_le_mul_of_nonneg_left hvol_sum_le (by positivity)
  have hvanish : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) {R : ℝ}, 0 < R → R < δ →
        ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 < ε := by
    intro ε hε
    obtain ⟨δ₀, hδ₀, hball⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hzd) (ε / 64) (by positivity)
    refine ⟨δ₀ / 2, by positivity, fun n R hR hRlt => ?_⟩
    have h2R_pos : 0 < 2 * R := by linarith
    have h2R_dist : dist (2 * R) 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos h2R_pos]
      linarith
    have hdens_dist := hball (show (2 * R) ∈ Ioi (0 : ℝ) from h2R_pos) h2R_dist
    rw [Real.dist_eq, sub_zero] at hdens_dist
    have hdens : volume.real (attracting ∩ ball c (2 * R)) / (π * (2 * R) ^ 2) < ε / 64 :=
      (le_abs_self _).trans_lt hdens_dist
    have hle := (hquant n hR).2
    linarith
  refine ⟨hquant, hvanish, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := hvanish ε hε
    refine ⟨δ, hδ, fun n C H hRlt => ?_⟩
    have hRpos : 0 < 2 * (Surgery.Crowd.width C n H * dist c (central H).val) := by
      have hw : 0 < Surgery.Crowd.width C n H :=
        lt_of_lt_of_le (by norm_num) (Surgery.Crowd.width_four C n H)
      have hd : 0 < dist c (central H).val := center_dist_pos hna H
      positivity
    exact hδ_lt n hRpos hRlt
  · rintro ⟨C₀, r₀, _, hr₀, _⟩
    refine ⟨r₀, hr₀, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδ_lt⟩ := hvanish ε hε
    have hgeom : Tendsto (fun k : ℕ => 3 * (r₀ * ((16 : ℝ)⁻¹) ^ k)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ => ((16 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa using (hpow.const_mul r₀).const_mul 3
    filter_upwards [hgeom.eventually (Iio_mem_nhds hδ)] with k hk n
    have hrk_pos : 0 < 3 * (r₀ * ((16 : ℝ)⁻¹) ^ k) := by positivity
    exact hδ_lt n hrk_pos hk

/-- **Original Theorem 4 (Exact 5-Cell Reduction Upgrade):**
Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_crowd_cluster_prefix_cells` so that:
- ALL 5 cells now carry `ZeroAttractingDensity c`, universal `¬Gap.Shielded c (m - 1) B` at
  fixed-gain scales, and universal uniform-in-`n` `Surgery.Circuit.near` `ℓ²` Koebe-density vanishing;
- Cell 1 additionally carries `StrictInterior` dynamical-zero accumulation
  (`∀ ρ > 0, ∃ q ≥ 1, ∃ y, (quad c)^[q] y = 0 ∧ dist y c < ρ`). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_shielded_window_density_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
          ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B) ∧
        (StrictInteriorMacroscopicWindowPeer c →
          ∀ ρ : ℝ, 0 < ρ → ∃ q : ℕ, 1 ≤ q ∧ ∃ y : ℂ, (quad c)^[q] y = 0 ∧ dist y c < ρ) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (n : ℕ) {R : ℝ}, 0 < R → R < δ →
            ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 < ε)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
          ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (n : ℕ) {R : ℝ}, 0 < R → R < δ →
            ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 < ε)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
          ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (n : ℕ) {R : ℝ}, 0 < R → R < δ →
            ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 < ε)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
          ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (n : ℕ) {R : ℝ}, 0 < R → R < δ →
            ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 < ε)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
          ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ (n : ℕ) {R : ℝ}, 0 < R → R < δ →
            ∑ G ∈ Surgery.Circuit.near c n R, (1 / (R * jac G)) ^ 2 < ε)} = 0 := by
  have hbase := volume_infiniteReturns_eq_zero_iff_fivefold_crowd_cluster_prefix_cells
  have hzd_null : volume {c : ℂ | Renorm.InfiniteReturns c ∧ ¬ZeroAttractingDensity c} = 0 :=
    ae_zero_attracting_density_of_exceptional.2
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
    · refine measure_mono_null (fun c hc => ?_) (measure_union_null h1 hzd_null)
      rcases hc with ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzf, hgm, hnotA, hdyn, _⟩
      by_cases hzd : ZeroAttractingDensity c
      · left
        have hna : c ∉ attracting := hinf.exceptional_mem.2
        have hsh : ∀ {δ B : ℝ}, 0 < δ → 1 ≤ B → ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B := fun hδ hB => (not_ample_gain_kills_shielded_and_forces_dynamical_zero_accumulation hna hnotA).1 hδ hB
        have hvan := (zeroAttractingDensity_near_and_crowd_window_l2_vanishing hna hzd).2.1
        have hsi_acc : StrictInteriorMacroscopicWindowPeer c →
            ∀ ρ : ℝ, 0 < ρ → ∃ q : ℕ, 1 ≤ q ∧ ∃ y : ℂ, (quad c)^[q] y = 0 ∧ dist y c < ρ :=
          fun hsi => ((macroscopicWindowPeer_barrier_roots_and_strictInterior_zero_accumulation
            hna hnotA hmac).2 hsi hinf.exceptional_mem.1).2
        exact ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, hdyn,
          hsh, hsi_acc, hvan⟩
      · exact Or.inr ⟨hinf, hzd⟩
    · refine measure_mono_null (fun c hc => ?_) h2
      rcases hc with ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, _⟩
      have hna : c ∉ attracting := hinf.exceptional_mem.2
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA,
        (fun hδ hB => (not_ample_gain_kills_shielded_and_forces_dynamical_zero_accumulation hna hnotA).1 hδ hB),
        (zeroAttractingDensity_near_and_crowd_window_l2_vanishing hna hzd).2.1⟩
    · refine measure_mono_null (fun c hc => ?_) (measure_union_null h3 hzd_null)
      rcases hc with ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hnhsc, hnpmsa, hnotA, _⟩
      by_cases hzd : ZeroAttractingDensity c
      · left
        have hna : c ∉ attracting := hinf.exceptional_mem.2
        exact ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA,
          (fun hδ hB => (not_ample_gain_kills_shielded_and_forces_dynamical_zero_accumulation hna hnotA).1 hδ hB),
          (zeroAttractingDensity_near_and_crowd_window_l2_vanishing hna hzd).2.1⟩
      · exact Or.inr ⟨hinf, hzd⟩
    · refine measure_mono_null (fun c hc => ?_) h4
      rcases hc with ⟨hinf, hh, hpeer, hmic, hzd, hnotA, _, _, _, hsub, _, _, _, _, _, hne, hnr, _⟩
      have hna : c ∉ attracting := hinf.exceptional_mem.2
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne,
        (fun hδ hB => (not_ample_gain_kills_shielded_and_forces_dynamical_zero_accumulation hna hnotA).1 hδ hB),
        (zeroAttractingDensity_near_and_crowd_window_l2_vanishing hna hzd).2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h5
      rcases hc with ⟨hinf, hh, humc, hmse, hzd, hnotA, _, _, _, hsub, _, _, _, _, _, hne, hnr, _⟩
      have hna : c ∉ attracting := hinf.exceptional_mem.2
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne,
        (fun hδ hB => (not_ample_gain_kills_shielded_and_forces_dynamical_zero_accumulation hna hnotA).1 hδ hB),
        (zeroAttractingDensity_near_and_crowd_window_l2_vanishing hna hzd).2.1⟩

end
end MandelbrotArea.QuadTransferKoebeShieldedWindowDensityBridge
