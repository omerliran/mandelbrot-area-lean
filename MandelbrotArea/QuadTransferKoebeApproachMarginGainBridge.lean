module

public import MandelbrotArea.QuadTransferKoebeShieldedWindowDensityBridge
public import MandelbrotArea.SurgeryApproachDichotomy
public import MandelbrotArea.SurgeryMarginBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 148: `Surgery.Approach.dichotomy` × `Surgery.Margin.multiplier` Clear-Disk Obstruction,
# Universal `Contacts.gain < 2 * Crowd.width` Lock, and Pointwise `¬Approach.Profile` on `Periods.hidden`

This bridge confronts `Surgery.Approach.dichotomy` / `Surgery.Approach.shrink` with
`Surgery.Margin.multiplier` and Pass 147's `ZeroAttractingDensity` `ℓ²` vanishing across
all 5 remaining open cells of `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`:

1. **Universal Clear-Disk `Approach.Profile` Lower-Radius & `Contacts.gain < 2 * Crowd.width` Lock
   (All 5 Cells):**
   At any `Visits.Low c C n` scale on `InfiniteReturns c ∧ ¬Ample c`, if `Schottky.clear c d (n - 1)`
   holds and `Surgery.Approach.Profile c C A n H` holds with `A ≥ 3 * 10^20`, then
   `Approach.dichotomy` produces a `Passage` tongue `Dirichlet.g G z` inside
   `closedBall c (Approach.radius c C n H)` with `2 * Crowd.width C n H * (A * times n H) < times n G * (1 - ‖z‖)`,
   while `Surgery.Margin.multiplier` caps `times (n - 1) G * (1 - ‖z‖) ≤ 2 * 10^21` whenever
   `Approach.radius c C n H ≤ d / 2` — a direct contradiction!
   Hence `d / 2 < Approach.radius c C n H` unconditionally. Taking `d = Contacts.proximity c (n - 2)`
   forces `Contacts.gain c (n - 1) + 1 < 2 * Crowd.width C n H` on every `Approach.Profile` scale
   (and forces `A * times n H < Crowd.total` whenever `2 * Crowd.width C n H ≤ Contacts.gain c (n - 1) + 1`).

2. **Pointwise Unconditional `¬Surgery.Approach.Profile` & `Crowd.total` Blowup on `Periods.hidden`
   (All of Cells 4 & 5, NO `Visits.Low`, NO `InfiniteReturns`, NO `ThickAt`):**
   Since `4 * Metric.infDist c Mᶜ ≤ Approach.radius c C n H` for every `H`,
   `Surgery.Approach.shrink` with `ε = 4 * Metric.infDist c Mᶜ` kills `Approach.Profile c C A n H`
   eventually for ALL `n` and ALL `H`, forcing `A * Crowd.times n H < Crowd.total` for every
   `C ≥ 1, A ≥ 1` and every `Cluster.Nearest c n H`.

3. **Cell 1 (`MacroscopicWindowPeer`) `2 * r k` Lower-Radius Lock & All-5-Cell `Profile` +
   `ZeroAttractingDensity` `Crowd.window` `ℓ²` Vanishing:**
   Specializes the clear-disk obstruction to `d = 4 * r k` at `n = period (U k)` on Cell 1,
   and fuses `Approach.shrink`, `Approach.dichotomy`, and Pass 147's `ZeroAttractingDensity`
   `ℓ²` vanishing across all 5 cells.

4. **Exact 5-Cell Reduction Upgrade:**
   Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_shielded_window_density_cells` with
   the universal `Contacts.gain < 2 * Crowd.width` lock on Cells 1–3 and the unconditional
   (no-`Low`) `¬Approach.Profile` / `Crowd.total` blowup on Cells 4–5.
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

namespace MandelbrotArea.QuadTransferKoebeApproachMarginGainBridge
noncomputable section

private lemma times_le_pred_add_one (n : ℕ) (G : ↑components) :
    Surgery.Crowd.times n G ≤ Surgery.Crowd.times (n - 1) G + 1 := by
  unfold Surgery.Crowd.times
  have hp : 0 < period G := period_pos G
  have hnat : n / period G ≤ (n - 1) / period G + 1 := by
    have hle : n ≤ (n - 1) + period G := by omega
    calc n / period G ≤ ((n - 1) + period G) / period G := Nat.div_le_div_right hle
      _ = (n - 1) / period G + 1 := Nat.add_div_right (n - 1) hp
  exact_mod_cast hnat

/-- **Original Theorem 1 (All 5 Cells — Universal Clear-Disk `Approach.Profile` Lower-Radius
Obstruction & `Contacts.gain c (n - 1) + 1 < 2 * Crowd.width C n H` Lock):** -/
public theorem not_ample_clear_disk_profile_lower_radius_and_gain_width_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c)
    {C A : ℝ} (hC : 1 ≤ C) (hA : (3 : ℝ) * 10 ^ 20 ≤ A) :
    (∀ᶠ n : ℕ in atTop, Visits.Low c C n →
      ∀ {d : ℝ}, 0 < d → Schottky.clear c d (n - 1) →
        ∀ H : ↑components, Surgery.Approach.Profile c C A n H →
          d / 2 < Surgery.Approach.radius c C n H) ∧
    (∀ᶠ n : ℕ in atTop, Visits.Low c C n →
      ∀ {d : ℝ}, 0 < d → Schottky.clear c d (n - 1) →
        ∀ H : ↑components, Cluster.Nearest c n H →
          Surgery.Approach.radius c C n H ≤ d / 2 →
            A * Surgery.Crowd.times n H <
              Surgery.Crowd.total c n (dist c (central H).val) (Surgery.Crowd.window c C n H)) ∧
    (∀ᶠ n : ℕ in atTop, Visits.Low c C n →
      ∀ H : ↑components, Surgery.Approach.Profile c C A n H →
        Contacts.gain c (n - 1) + 1 < 2 * Surgery.Crowd.width C n H) ∧
    (∀ᶠ n : ℕ in atTop, Visits.Low c C n →
      ∀ H : ↑components, Cluster.Nearest c n H →
        2 * Surgery.Crowd.width C n H ≤ Contacts.gain c (n - 1) + 1 →
          A * Surgery.Crowd.times n H <
            Surgery.Crowd.total c n (dist c (central H).val) (Surgery.Crowd.window c C n H)) := by
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hA1 : 1 ≤ A := by linarith
  have hdich := Surgery.Approach.dichotomy hinf hC hA1 hnotA (0 : ℝ)
  have hrad : ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
      ∀ {d : ℝ}, 0 < d → Schottky.clear c d (n - 1) →
        ∀ H : ↑components, Surgery.Approach.Profile c C A n H →
          d / 2 < Surgery.Approach.radius c C n H := by
    filter_upwards [hdich, eventually_ge_atTop 2] with n hn hn2 hlow d hd hclear H hprof
    by_contra hle
    push Not at hle
    obtain ⟨G, hpass, _⟩ := hn hlow H hprof
    obtain ⟨z, hz1, hzdist, hzmult⟩ := hpass.hit
    have hzdist' : dist c (Dirichlet.g G z) ≤ d / 2 := by
      rw [dist_comm]
      exact hzdist.trans hle
    have hzlt : dist c (Dirichlet.g G z) < d := by linarith
    have hmarg := Surgery.Margin.multiplier hna hclear hzlt hz1
    have h1mz_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have h1mz_le1 : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
    have htimes_nn : 0 ≤ Surgery.Crowd.times (n - 1) G := Surgery.Crowd.times_nonneg (n - 1) G
    have hgap : d / 2 ≤ d - dist c (Dirichlet.g G z) := by linarith
    have hstep1 : Surgery.Crowd.times (n - 1) G * (d / 2) * (1 - ‖z‖) ≤ (10 : ℝ) ^ 21 * d := by
      calc Surgery.Crowd.times (n - 1) G * (d / 2) * (1 - ‖z‖)
          ≤ Surgery.Crowd.times (n - 1) G * (d - dist c (Dirichlet.g G z)) * (1 - ‖z‖) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgap htimes_nn) h1mz_pos.le
        _ ≤ (10 : ℝ) ^ 21 * d := hmarg
    have hpred_cap : Surgery.Crowd.times (n - 1) G * (1 - ‖z‖) ≤ 2 * (10 : ℝ) ^ 21 := by
      have hmul : (Surgery.Crowd.times (n - 1) G * (1 - ‖z‖)) * d ≤ (2 * (10 : ℝ) ^ 21) * d := by
        linarith
      exact le_of_mul_le_mul_right hmul hd
    have hcur_cap : Surgery.Crowd.times n G * (1 - ‖z‖) ≤ 2 * (10 : ℝ) ^ 21 + 1 := by
      have ht_le := times_le_pred_add_one n G
      have h1 : Surgery.Crowd.times n G * (1 - ‖z‖) ≤
          (Surgery.Crowd.times (n - 1) G + 1) * (1 - ‖z‖) :=
        mul_le_mul_of_nonneg_right ht_le h1mz_pos.le
      linarith
    have hw4 : 4 ≤ Surgery.Crowd.width C n H := Surgery.Crowd.width_four C n H
    have ht1 : 1 ≤ Surgery.Crowd.times n H := Surgery.Crowd.times_one hprof.nearest.1
    have hlower : 8 * A ≤ 2 * Surgery.Crowd.width C n H * (A * Surgery.Crowd.times n H) := by
      have hA_nn : 0 ≤ A := by linarith
      have hAt : A ≤ A * Surgery.Crowd.times n H := le_mul_of_one_le_right hA_nn ht1
      nlinarith
    linarith
  have hgain : ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
      ∀ H : ↑components, Surgery.Approach.Profile c C A n H →
        Contacts.gain c (n - 1) + 1 < 2 * Surgery.Crowd.width C n H := by
    filter_upwards [hrad, eventually_ge_atTop 2] with n hn hn2 hlow H hprof
    have hclear_prox : Schottky.clear c (Contacts.proximity c (n - 2)) (n - 1) := by
      have hsub : n - 2 + 1 = n - 1 := by omega
      simpa [hsub] using Contacts.gap_clear c (n - 2)
    have hd_pos : 0 < Contacts.proximity c (n - 2) := Contacts.proximity_pos hna (n - 2)
    have hlt := hn hlow hd_pos hclear_prox H hprof
    have hdist_eq : dist c (central H).val = Contacts.proximity c (n - 1) := by
      have hspec := Contacts.closest_spec c (n - 1)
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub] at hspec
      exact le_antisymm (hprof.nearest.2 _ hspec.1) (hspec.2 _ hprof.nearest.1)
    have hprox_pos : 0 < Contacts.proximity c (n - 1) := Contacts.proximity_pos hna (n - 1)
    unfold Surgery.Approach.radius at hlt
    rw [hdist_eq] at hlt
    have hsub2 : n - 1 - 1 = n - 2 := by omega
    unfold Contacts.gain
    rw [hsub2, sub_add_cancel, div_lt_iff₀ hprox_pos]
    linarith
  refine ⟨hrad, ?_, hgain, ?_⟩
  · filter_upwards [hrad] with n hn hlow d hd hclear H hnear hle
    by_contra hcost
    push Not at hcost
    exact (hn hlow hd hclear H ⟨hnear, hcost⟩).not_ge hle
  · filter_upwards [hgain] with n hn hlow H hnear hle
    by_contra hcost
    push Not at hcost
    exact (hn hlow H ⟨hnear, hcost⟩).not_ge hle

/-- **Original Theorem 2 (Cells 4 & 5 — Pointwise Unconditional `¬Surgery.Approach.Profile`
and `Crowd.total` Blowup on ALL of `Periods.hidden`, NO `Visits.Low` or `InfiniteReturns` needed):** -/
public theorem hidden_kills_approach_profile_and_forces_unconditional_crowd_total_blowup
    {c : ℂ} (hh : c ∈ Periods.hidden) {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) :
    (∀ᶠ n : ℕ in atTop, ∀ H : ↑components, ¬Surgery.Approach.Profile c C A n H) ∧
    (∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      A * Surgery.Crowd.times n H <
        Surgery.Crowd.total c n (dist c (central H).val) (Surgery.Crowd.window c C n H)) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  have hna : c ∉ attracting := fun hatt => hh.2 (subset_closure hatt)
  have hshrink := Surgery.Approach.shrink hna hC hA (show 0 < 4 * Metric.infDist c Mᶜ by positivity)
  have hkill : ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, ¬Surgery.Approach.Profile c C A n H := by
    filter_upwards [hshrink] with n hn H hprof
    have hlt : Surgery.Approach.radius c C n H < 4 * Metric.infDist c Mᶜ := hn H hprof
    have hdist : Metric.infDist c Mᶜ ≤ dist c (central H).val := hmax.2.2.2 H
    have hw4 : 4 ≤ Surgery.Crowd.width C n H := Surgery.Crowd.width_four C n H
    have hge : 4 * Metric.infDist c Mᶜ ≤ Surgery.Approach.radius c C n H := by
      unfold Surgery.Approach.radius
      nlinarith
    linarith
  refine ⟨hkill, ?_⟩
  filter_upwards [hkill] with n hn H hnear
  by_contra hcost
  push Not at hcost
  exact hn H ⟨hnear, hcost⟩

/-- **Original Theorem 3 (Cell 1 `2 * r k` Lower-Radius Lock & All-5-Cell `Approach.Profile`
+ `ZeroAttractingDensity` `Crowd.window` `ℓ²` Vanishing & Super-Exponential Period-Jump Fusion):** -/
public theorem macroscopicWindowPeer_and_zeroAttractingDensity_profile_window_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hnotA : ¬Ample c) :
    (MacroscopicWindowPeer c →
      ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
        (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
        Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun k => period (U k)) atTop atTop ∧
        (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val < 4 * r k) ∧
        (∀ {C A : ℝ}, 1 ≤ C → (3 : ℝ) * 10 ^ 20 ≤ A →
          ∀ᶠ k in atTop, 0 < r k → dist c (central (U k)).val < 4 * r k →
            Visits.Low c C (period (U k)) →
            (∀ H : ↑components, Surgery.Approach.Profile c C A (period (U k)) H →
              2 * r k < Surgery.Approach.radius c C (period (U k)) H ∧
              2 * r k < Surgery.Crowd.width C (period (U k)) H * dist c (central (U k)).val) ∧
            (∀ H : ↑components, Cluster.Nearest c (period (U k)) H →
              Surgery.Crowd.width C (period (U k)) H * dist c (central (U k)).val ≤ 2 * r k →
                A * Surgery.Crowd.times (period (U k)) H <
                  Surgery.Crowd.total c (period (U k)) (dist c (central H).val)
                    (Surgery.Crowd.window c C (period (U k)) H)))) ∧
    (ZeroAttractingDensity c →
      ∀ {C A : ℝ} (K : ℝ) {ε : ℝ}, 1 ≤ C → (3 : ℝ) * 10 ^ 20 ≤ A → 0 < ε →
        ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
          ∀ H : ↑components, Surgery.Approach.Profile c C A n H →
            Contacts.gain c (n - 1) + 1 < 2 * Surgery.Crowd.width C n H ∧
            ∑ G ∈ Surgery.Crowd.window c C n H,
              (1 / (2 * Surgery.Approach.radius c C n H * jac G)) ^ 2 < ε ∧
            ∃ G : ↑components,
              Surgery.Approach.Passage c n (dist c (central H).val)
                (Surgery.Crowd.width C n H) (A * Surgery.Crowd.times n H) G ∧
              Real.exp K * (Surgery.Crowd.width C n H * A * period G) < 2 * (period H : ℝ) ∧
              ¬Surgery.Approach.Encounter c G K) := by
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  constructor
  · rintro ⟨U, r, hwin, hr0, hper, hfreq⟩
    refine ⟨U, r, hwin, hr0, hper, hfreq, fun {C A} hC hA => ?_⟩
    have hlock := (not_ample_clear_disk_profile_lower_radius_and_gain_width_lock hinf hnotA hC hA).1
    filter_upwards [hwin, hper.eventually hlock] with k hwk hk hrk hdist hlow
    have hclear : Schottky.clear c (4 * r k) (period (U k) - 1) := by
      intro t ht i hi
      have ht_in : t ∈ ball (central (U k)).val (8 * r k) := by
        rw [Metric.mem_ball] at ht ⊢
        have htri := dist_triangle t c (central (U k)).val
        linarith
      exact hwk.free t ht_in i hi
    have hprof_rad : ∀ H : ↑components, Surgery.Approach.Profile c C A (period (U k)) H →
        2 * r k < Surgery.Approach.radius c C (period (U k)) H ∧
        2 * r k < Surgery.Crowd.width C (period (U k)) H * dist c (central (U k)).val := by
      intro H hprof
      have h1 := hk hlow (show 0 < 4 * r k by positivity) hclear H hprof
      have hrad : 2 * r k < Surgery.Approach.radius c C (period (U k)) H := by linarith
      have hdist_le : dist c (central H).val ≤ dist c (central (U k)).val :=
        hprof.nearest.2 (U k) le_rfl
      have hw_pos : 0 < Surgery.Crowd.width C (period (U k)) H :=
        lt_of_lt_of_le (by norm_num) (Surgery.Crowd.width_four C (period (U k)) H)
      have h2 : Surgery.Approach.radius c C (period (U k)) H ≤
          Surgery.Crowd.width C (period (U k)) H * dist c (central (U k)).val :=
        mul_le_mul_of_nonneg_left hdist_le hw_pos.le
      exact ⟨hrad, hrad.trans_le h2⟩
    refine ⟨hprof_rad, fun H hnear hle => ?_⟩
    by_contra hcost
    push Not at hcost
    exact (hprof_rad H ⟨hnear, hcost⟩).2.not_ge hle
  · intro hzd C A K ε hC hA hε
    have hA1 : 1 ≤ A := by linarith
    have hgain := (not_ample_clear_disk_profile_lower_radius_and_gain_width_lock hinf hnotA hC hA).2.2.1
    have hdich := Surgery.Approach.dichotomy hinf hC hA1 hnotA K
    have hfar := Surgery.Approach.eventually_far hinf hC hA1 hnotA K
    obtain ⟨δ, hδ, hwin_l2⟩ := (zeroAttractingDensity_near_and_crowd_window_l2_vanishing hna hzd).2.2.1 ε hε
    have hshrink := Surgery.Approach.shrink hna hC hA1 (show 0 < δ / 2 by positivity)
    filter_upwards [hgain, hdich, hfar, hshrink] with n hgn hd hf hs hlow H hprof
    have hlt_δ : 2 * (Surgery.Crowd.width C n H * dist c (central H).val) < δ := by
      have hrad_lt := hs H hprof
      unfold Surgery.Approach.radius at hrad_lt
      linarith
    have hl2 : ∑ G ∈ Surgery.Crowd.window c C n H,
        (1 / (2 * Surgery.Approach.radius c C n H * jac G)) ^ 2 < ε :=
      hwin_l2 n H hlt_δ
    obtain ⟨G, hpass, hper_jump⟩ := hd hlow H hprof
    exact ⟨hgn hlow H hprof, hl2, ⟨G, hpass, hper_jump, hf H hprof G hpass⟩⟩

/-- **Original Theorem 4 (Exact 5-Cell Reduction Upgrade):**
Upgrades `volume_infiniteReturns_eq_zero_iff_fivefold_shielded_window_density_cells` so that:
- Cells 1–3 carry the universal `Visits.Low` `Profile → Contacts.gain c (n - 1) + 1 < 2 * Crowd.width C n H`
  and `Crowd.window` `ℓ²` vanishing locks;
- Cells 4–5 (`Periods.hidden`) carry the **unconditional** (no `Visits.Low`!) `¬Approach.Profile c C A n H`
  and `A * Crowd.times n H < Crowd.total` blowup for all `C ≥ 1, A ≥ 1`. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_approach_margin_gain_cells :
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
        (∀ {C A : ℝ}, 1 ≤ C → (3 : ℝ) * 10 ^ 20 ≤ A →
          ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
            ∀ H : ↑components, Surgery.Approach.Profile c C A n H →
              Contacts.gain c (n - 1) + 1 < 2 * Surgery.Crowd.width C n H)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
          ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B) ∧
        (∀ {C A : ℝ}, 1 ≤ C → (3 : ℝ) * 10 ^ 20 ≤ A →
          ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
            ∀ H : ↑components, Surgery.Approach.Profile c C A n H →
              Contacts.gain c (n - 1) + 1 < 2 * Surgery.Crowd.width C n H)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∀ {δ B : ℝ}, 0 < δ → 1 ≤ B →
          ∀ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m → ¬Gap.Shielded c (m - 1) B) ∧
        (∀ {C A : ℝ}, 1 ≤ C → (3 : ℝ) * 10 ^ 20 ≤ A →
          ∀ᶠ n : ℕ in atTop, Visits.Low c C n →
            ∀ H : ↑components, Surgery.Approach.Profile c C A n H →
              Contacts.gain c (n - 1) + 1 < 2 * Surgery.Crowd.width C n H)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {C A : ℝ}, 1 ≤ C → 1 ≤ A →
          ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, ¬Surgery.Approach.Profile c C A n H ∧
            (Cluster.Nearest c n H → A * Surgery.Crowd.times n H <
              Surgery.Crowd.total c n (dist c (central H).val) (Surgery.Crowd.window c C n H)))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {C A : ℝ}, 1 ≤ C → 1 ≤ A →
          ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, ¬Surgery.Approach.Profile c C A n H ∧
            (Cluster.Nearest c n H → A * Surgery.Crowd.times n H <
              Surgery.Crowd.total c n (dist c (central H).val) (Surgery.Crowd.window c C n H)))} = 0 := by
  have hbase := volume_infiniteReturns_eq_zero_iff_fivefold_shielded_window_density_cells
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
      rcases hc with ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, hdyn, hsh, hsi, _⟩
      exact ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, hdyn, hsh, hsi,
        fun hC hA => (not_ample_clear_disk_profile_lower_radius_and_gain_width_lock hinf hnotA hC hA).2.2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h2
      rcases hc with ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hsh, _⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, hsh,
        fun hC hA => (not_ample_clear_disk_profile_lower_radius_and_gain_width_lock hinf hnotA hC hA).2.2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h3
      rcases hc with ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA, hsh, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA, hsh,
        fun hC hA => (not_ample_clear_disk_profile_lower_radius_and_gain_width_lock hinf hnotA hC hA).2.2.1⟩
    · refine measure_mono_null (fun c hc => ?_) h4
      rcases hc with ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, _, _⟩
      refine ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, fun hC hA => ?_⟩
      have hk := hidden_kills_approach_profile_and_forces_unconditional_crowd_total_blowup hh hC hA
      filter_upwards [hk.1, hk.2] with n hn1 hn2 H
      exact ⟨hn1 H, hn2 H⟩
    · refine measure_mono_null (fun c hc => ?_) h5
      rcases hc with ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne, _, _⟩
      refine ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne, fun hC hA => ?_⟩
      have hk := hidden_kills_approach_profile_and_forces_unconditional_crowd_total_blowup hh hC hA
      filter_upwards [hk.1, hk.2] with n hn1 hn2 H
      exact ⟨hn1 H, hn2 H⟩

end
end MandelbrotArea.QuadTransferKoebeApproachMarginGainBridge
