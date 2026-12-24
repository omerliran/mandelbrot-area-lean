module

public import MandelbrotArea.QuadTransferKoebeFiniteSheetGainLowBridge
public import MandelbrotArea.DoubleCoverage
public import MandelbrotArea.SurgeryBlocksCrowd
public import MandelbrotArea.SurgeryCascadeEvery
public import MandelbrotArea.SurgeryCascadeTwo
public import MandelbrotArea.SurgeryCascadeGain
public import MandelbrotArea.SurgeryCompanionAlternative
public import MandelbrotArea.SurgeryCompanionShape
public import MandelbrotArea.SurgeryCompanionCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 150: Vacuous-`Shield` All-`m` `Surgery.Blocks.crowd`, No-`Low` Exact Period-Doubling Satellites
# on Cell 1 `StrictInterior`, Universal `Surgery.Cascade` + `Surgery.Companion` Locks, and
# `Periods.hidden` Boundary-Collar Elongated Companions

This bridge combines four independent obstructions across the 5 remaining open cells of
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0`:

1. **No-`Low` Exact Period-Doubling Satellites at Fixed-Gain Scales & Cell 1 `StrictInterior`:**
   Using `Double.neighbors` (`DoubleCoverage.lean`, which requires NO `Visits.Low` hypothesis!),
   at every large scale `n` with `δ ≤ Contacts.gain c n` on any `c ∈ exceptional` with `¬Ample c`,
   no component of period `< n + 1` can lie within `ε * Contacts.proximity c n` of
   `central (Contacts.closest c n)` for any `0 < ε ≤ δ`. Hence `Double.neighbors` forces an
   exact period-doubling companion `G` with `period G = 2 * (n + 1)` and
   `dist (central G).val (central (Contacts.closest c n)).val < ε * Contacts.proximity c n`.
   In particular, every active Cell 1 `StrictInteriorMacroscopicWindowPeer` scale `U k` carries an
   exact period-`2 * period (U k)` satellite at arbitrarily small relative distance `o(proximity)`.

2. **Vacuous `m / (M + 1) = 0` `Surgery.Blocks.crowd` — All-`m ≤ M` Exact-Period Crowding &
   Factor-2 Proximity-Drop Dichotomy (All 5 Cells):**
   Upgrades Pass 149's `m = 1` `FiniteSheet.crowd` bound to every fixed `m ≤ M`: setting
   `ℓ = M + 1 > 0` makes `m / ℓ = 0`, so `Surgery.FiniteSheet.Shield c H (m / ℓ) 1` holds vacuously.
   Consequently, at every fixed-gain scale `δ ≤ Contacts.gain c n` with `Visits.Low c A (n + 1 + m)`
   (`1 ≤ m ≤ M`), either `Contacts.proximity c (n + m) < Contacts.proximity c n / 2` (a factor-2
   proximity collapse within `m` steps) or `Surgery.SingleDeep.Many c (Contacts.closest c n) m δ K q`
   holds for arbitrarily large `q`.

3. **Universal `Surgery.Cascade` + `Surgery.Companion` Locks (All 5 Cells):**
   Packages `Surgery.Cascade.every`, `Surgery.Cascade.two`, `Surgery.Cascade.companion`, and
   `Surgery.Companion.obstruction` (`¬Surgery.Companion.atScale`).

4. **`Periods.hidden` Boundary-Collar Elongated Companions (Cells 4 & 5, No `Low` & No `¬Ample`)
   & Exact 5-Cell Reduction Upgrade:**
   On every `c ∈ Periods.hidden` with center-free disk `ball c R₀ ⊆ Periods.hidden`,
   `Surgery.Companion.move` cannot step strictly closer than `R₀`, so EVERY hyperbolic component `H`
   in the boundary collar `dist c (central H).val < R₀ + 1 / (32768 * jac H)` MUST be elongated
   (`2 * π ≤ jac H ^ 2 * volume.real H.val`) and carry a distinct companion `G ≠ H` of period
   `≤ period H` within `dist (central G).val (central H).val * jac H < A₀` (via `Companion.shape`).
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

namespace MandelbrotArea.QuadTransferKoebeBlocksCascadeDoublingBridge
noncomputable section

/-- Original Theorem 1 (No-`Low` Exact Period-Doubling Satellites at Fixed-Gain Scales & Cell 1
`StrictInteriorMacroscopicWindowPeer`). -/
public theorem not_ample_fixed_gain_forces_exact_period_doubling_and_strictInterior_doubling
    {c : ℂ} (hc : c ∈ exceptional) (hnotA : ¬Ample c) :
    (∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε ≤ δ →
      ∀ᶠ n : ℕ in atTop, δ ≤ Contacts.gain c n →
        ∃ G : ↑components, period G = 2 * (n + 1) ∧
          dist (central G).val (central (Contacts.closest c n)).val <
            ε * Contacts.proximity c n ∧
          dist c (central G).val < (1 + ε) * Contacts.proximity c n) ∧
    (StrictInteriorMacroscopicWindowPeer c →
      ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
        0 < ε ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto (fun k => period (U k)) atTop atTop ∧
        (∃ᶠ k in atTop, 0 < r k ∧ 2 ≤ period (U k) ∧
          dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
          ε ≤ Contacts.gain c (period (U k) - 1)) ∧
        (∀ {η : ℝ}, 0 < η → ∀ᶠ k in atTop, 0 < r k →
          dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ∃ G : ↑components, period G = 2 * period (U k) ∧
            dist (central G).val (central (Contacts.closest c (period (U k) - 1))).val <
              η * Contacts.proximity c (period (U k) - 1))) := by
  have hpart1 : ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ε ≤ δ →
      ∀ᶠ n : ℕ in atTop, δ ≤ Contacts.gain c n →
        ∃ G : ↑components, period G = 2 * (n + 1) ∧
          dist (central G).val (central (Contacts.closest c n)).val <
            ε * Contacts.proximity c n ∧
          dist c (central G).val < (1 + ε) * Contacts.proximity c n := by
    intro δ ε hδ hε hεδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Double.neighbors hc.2 hnotA hε)
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn hgain
    let H := Contacts.closest c n
    have hpos : 0 < Contacts.gain c n := lt_of_lt_of_le hδ hgain
    have hper : period H = n + 1 := (Contacts.gap_at_gain hc.2 hpos).1
    have hnear : Cluster.Nearest c (n + 1) H := Contacts.closest_spec c n
    obtain ⟨G, hGper, hGdist⟩ := hN (n + 1) (by omega) H hnear
    have hGdist' : dist (central G).val (central H).val < ε * Contacts.proximity c n := hGdist
    have hGc : dist c (central G).val < (1 + ε) * Contacts.proximity c n := by
      have htri := dist_triangle_right c (central G).val (central H).val
      change dist c (central G).val ≤ dist c (central H).val +
        dist (central G).val (central H).val at htri
      have hprox : dist c (central H).val = Contacts.proximity c n := rfl
      linarith
    have hprev : (1 + δ) * Contacts.proximity c n ≤ Contacts.proximity c (n - 1) := by
      have hpp := Contacts.proximity_pos hc.2 n
      rw [Contacts.gain, le_sub_iff_add_le, le_div_iff₀ hpp] at hgain
      linarith
    rcases hGper with hlt | heq
    · exfalso
      have hle : period G ≤ n := by omega
      have hge : Contacts.proximity c (n - 1) ≤ dist c (central G).val := by
        have hspec := (Contacts.closest_spec c (n - 1)).2 G
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub] at hspec
        exact hspec hle
      have hpp := Contacts.proximity_pos hc.2 n
      have hmono : (1 + ε) * Contacts.proximity c n ≤ (1 + δ) * Contacts.proximity c n := by
        nlinarith
      linarith
    · exact ⟨G, by omega, hGdist', hGc⟩
  refine ⟨hpart1, ?_⟩
  intro hstrict
  obtain ⟨ε, U, r, hε, hwin, hr0, hper_top, hfreq, _⟩ :=
    strictInteriorMacroscopicWindowPeer_prefixPacking_and_barrier_lock hc.2 hnotA hstrict
  refine ⟨ε, U, r, hε, hr0, hper_top, hfreq, ?_⟩
  intro η hη
  let η' := min η ε
  have hη'_pos : 0 < η' := lt_min hη hε
  have hη'_le_ε : η' ≤ ε := min_le_right η ε
  have hη'_le_η : η' ≤ η := min_le_left η ε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpart1 hε hη'_pos hη'_le_ε)
  have hev_per : ∀ᶠ k in atTop, max 2 (N + 1) ≤ period (U k) :=
    hper_top.eventually (eventually_ge_atTop (max 2 (N + 1)))
  filter_upwards [hwin, hev_per] with k hwk hpk hrk hdist
  have hp2 : 2 ≤ period (U k) := le_trans (le_max_left _ _) hpk
  have h4lt : dist c (central (U k)).val < 4 * r k := by
    have h1 : (4 / (1 + ε)) * r k < 4 * r k := by
      apply mul_lt_mul_of_pos_right _ hrk
      rw [div_lt_iff₀ (by linarith)]
      linarith
    exact lt_of_le_of_lt hdist h1
  have hprev_ge : 4 * r k ≤ Contacts.proximity c (period (U k) - 2) := by
    have hspec := Contacts.closest_spec c (period (U k) - 2)
    have hle : period (Contacts.closest c (period (U k) - 2)) ≤ period (U k) - 1 := by
      have := hspec.1
      omega
    by_contra hlt
    push Not at hlt
    have hhit := (central_hit (Contacts.closest c (period (U k) - 2))).hit
    have hmem_ball : (central (Contacts.closest c (period (U k) - 2))).val ∈
        ball (central (U k)).val (8 * r k) := by
      rw [Metric.mem_ball]
      have htri := dist_triangle (central (Contacts.closest c (period (U k) - 2))).val c
        (central (U k)).val
      have hprox : dist c (central (Contacts.closest c (period (U k) - 2))).val =
          Contacts.proximity c (period (U k) - 2) := rfl
      rw [dist_comm (central (Contacts.closest c (period (U k) - 2))).val c] at htri
      linarith
    exact hwk.free (central (Contacts.closest c (period (U k) - 2))).val hmem_ball
      (period (Contacts.closest c (period (U k) - 2)) - 1)
      (by have := period_pos (Contacts.closest c (period (U k) - 2)); omega) hhit
  have hcur_le : Contacts.proximity c (period (U k) - 1) ≤ dist c (central (U k)).val := by
    have hspec := (Contacts.closest_spec c (period (U k) - 1)).2 (U k)
    have hsub : period (U k) - 1 + 1 = period (U k) := by omega
    rw [hsub] at hspec
    exact hspec le_rfl
  have hgain : ε ≤ Contacts.gain c (period (U k) - 1) := by
    have hpp := Contacts.proximity_pos hc.2 (period (U k) - 1)
    have hsub : period (U k) - 1 - 1 = period (U k) - 2 := by omega
    rw [Contacts.gain, hsub, le_sub_iff_add_le, le_div_iff₀ hpp]
    have hmul : (1 + ε) * dist c (central (U k)).val ≤ 4 * r k := by
      have h1 : (1 + ε) * ((4 / (1 + ε)) * r k) = 4 * r k := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hdist (by linarith : (0 : ℝ) ≤ 1 + ε)]
    nlinarith
  have hgeN : N ≤ period (U k) - 1 := by
    have := le_trans (le_max_right _ _) hpk
    omega
  obtain ⟨G, hGper, hGdist, _⟩ := hN (period (U k) - 1) hgeN hgain
  have hpp := Contacts.proximity_pos hc.2 (period (U k) - 1)
  refine ⟨G, by omega, lt_of_lt_of_le hGdist (mul_le_mul_of_nonneg_right hη'_le_η hpp.le)⟩

/-- Vacuous `Shield` at `m = 0`: `PreimageScale.Earlier c 0 z` is empty, so
`Surgery.FiniteSheet.Shield c H 0 B` holds unconditionally for all `c, H, B`. -/
public lemma finiteSheet_shield_zero (c : ℂ) (H : ↑components) (B : ℝ) :
    Surgery.FiniteSheet.Shield c H 0 B := by
  rintro z ⟨i, hi, _⟩
  omega

/-- Original Theorem 2 (Vacuous `m / (M + 1) = 0` `Surgery.Blocks.crowd` — All-`m ≤ M` Crowding &
Factor-2 Proximity-Drop Dichotomy across All 5 Cells). -/
public theorem not_ample_vacuous_blocks_all_m_crowding_and_gain_dichotomy
    {c : ℂ} (hc : c ∈ exceptional) (hnotA : ¬Ample c)
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ,
      (∀ᶠ p : ℕ in atTop, ∀ (H : ↑components) (m : ℕ), period H = p → m ≤ M →
        Visits.Low c A (p + m) → Surgery.OneBranch.Stage c H m δ →
          Surgery.SingleDeep.Many c H m δ K q) ∧
      (∀ᶠ n : ℕ in atTop, δ ≤ Contacts.gain c n → ∀ m ≤ M,
        Visits.Low c A (n + 1 + m) →
          Contacts.proximity c (n + m) < Contacts.proximity c n / 2 ∨
          Surgery.SingleDeep.Many c (Contacts.closest c n) m δ K q) := by
  obtain ⟨K, hK, hcrowd⟩ :=
    Surgery.Blocks.crowd hc hnotA hA (le_refl (1 : ℝ)) (Nat.succ_pos M) hδ hδ1
  refine ⟨K, hK, fun q => ?_⟩
  have hpartA : ∀ᶠ p : ℕ in atTop, ∀ (H : ↑components) (m : ℕ), period H = p → m ≤ M →
      Visits.Low c A (p + m) → Surgery.OneBranch.Stage c H m δ →
        Surgery.SingleDeep.Many c H m δ K q := by
    filter_upwards [hcrowd q] with p hp H m hper hm hlow hstage
    have hdiv : m / (M + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hsh : Surgery.FiniteSheet.Shield c H (m / (M + 1)) 1 := by
      rw [hdiv]
      exact finiteSheet_shield_zero c H 1
    exact hp H m hper hlow hstage hsh
  refine ⟨hpartA, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpartA
  filter_upwards [eventually_ge_atTop (max N (M + 1))] with n hn hgain m hm hlow
  let H := Contacts.closest c n
  have hpos : 0 < Contacts.gain c n := lt_of_lt_of_le hδ hgain
  have hper : period H = n + 1 := (Contacts.gap_at_gain hc.2 hpos).1
  have hnear : Cluster.Nearest c (period H) H := by
    rw [hper]
    exact Contacts.closest_spec c n
  have hinit : Schottky.clear c ((1 + δ) * dist c (central H).val) (period H - 1) := by
    intro x hx i hi hcrit
    obtain ⟨G, rfl, hGdvd⟩ := LocalSize.hit hcrit
    have hGper : period G ≤ n := by
      have h1 : period G ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hGdvd
      omega
    have hprev : (1 + δ) * Contacts.proximity c n ≤ Contacts.proximity c (n - 1) := by
      have hpp := Contacts.proximity_pos hc.2 n
      rw [Contacts.gain, le_sub_iff_add_le, le_div_iff₀ hpp] at hgain
      linarith
    have hge : Contacts.proximity c (n - 1) ≤ dist c (central G).val := by
      have hspec := (Contacts.closest_spec c (n - 1)).2 G
      have hsub : n - 1 + 1 = n := by omega
      rw [hsub] at hspec
      exact hspec hGper
    rw [Metric.mem_ball, dist_comm] at hx
    have hprox : dist c (central H).val = Contacts.proximity c n := rfl
    rw [hprox] at hx
    linarith
  by_cases hdrop : Contacts.proximity c (n + m) < Contacts.proximity c n / 2
  · exact Or.inl hdrop
  · push Not at hdrop
    right
    have hcf : Schottky.clear c (dist c (central H).val / 2) (period H + m) := by
      intro x hx i hi hcrit
      obtain ⟨G, rfl, hGdvd⟩ := LocalSize.hit hcrit
      have hGper : period G ≤ n + m + 1 := by
        have h1 : period G ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hGdvd
        omega
      have hge : Contacts.proximity c (n + m) ≤ dist c (central G).val :=
        (Contacts.closest_spec c (n + m)).2 G hGper
      rw [Metric.mem_ball, dist_comm] at hx
      have hprox : dist c (central H).val = Contacts.proximity c n := rfl
      rw [hprox] at hx
      linarith
    have hstage : Surgery.OneBranch.Stage c H m δ :=
      ⟨by omega, hnear, hinit, hcf⟩
    exact hN (n + 1) (by have := le_trans (le_max_left _ _) hn; omega) H m hper hm hlow hstage

/-- Original Theorem 3 (Universal `Surgery.Cascade` + `Surgery.Companion` Locks across All 5 Cells). -/
public theorem not_ample_cascade_gain_low_and_companion_obstruction
    {c : ℂ} (hc : c ∈ exceptional) (hnotA : ¬Ample c)
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    (∀ᶠ n : ℕ in atTop, δ ≤ Contacts.gain c n → ∀ m : ℕ, Visits.Low c A (n + 1 + m) →
      ∃ G : ↑components, n + 1 < period G ∧ period G ≤ min (n + 1 + m) (2 * (n + 1)) ∧
        dist c (central G).val < (1 + δ) * Contacts.proximity c n) ∧
    (∀ᶠ n : ℕ in atTop, Visits.Low c A n → ∀ H : ↑components, Cluster.Nearest c n H →
      ∃ G : ↑components, period G ≠ period H ∧ period G ≤ min n (2 * period H) ∧
        dist c (central G).val < (1 + δ) * dist c (central H).val) ∧
    (∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, δ ≤ Contacts.gain c n → ∀ m : ℕ,
      Visits.Low c A (n + 1 + m) →
        ∃ i < m, min (‖critical i c‖ ^ 2) (‖critical (n + 1 + i) c‖ ^ 2) <
          K * ‖critical n c‖ ^ 2) ∧
    (∀ {C A' B : ℝ}, 1 ≤ C → 1 ≤ A' → 0 ≤ B →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
        ∀ R : ℝ, dist c (central H).val ≤ R → ¬Surgery.Companion.atScale c C n H R A' B) := by
  refine ⟨Surgery.Cascade.every hc hnotA hA hδ, Surgery.Cascade.two hc hnotA hA hδ, ?_, ?_⟩
  · obtain ⟨K, hK, hcomp⟩ := Surgery.Cascade.companion hA hδ
    exact ⟨K, hK, hcomp hc hnotA⟩
  · intro C A' B hC hA' hB
    exact Surgery.Companion.obstruction hc.2 hC hA' hB hnotA

/-- Original Theorem 4 (`Periods.hidden` Boundary-Collar Elongated Companions — No `Low`,
No `¬Ample`, Cells 4 & 5). -/
public theorem hidden_boundary_collar_forces_elongated_companion :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ {c : ℂ}, c ∈ Periods.hidden →
      ∃ R₀ : ℝ, 0 < R₀ ∧ (∀ H : ↑components, R₀ ≤ dist c (central H).val) ∧
        ∀ H : ↑components, dist c (central H).val < R₀ + 1 / (32768 * jac H) →
          2 * π ≤ jac H ^ 2 * volume.real H.val ∧
          ∃ G : ↑components, G ≠ H ∧ period G ≤ period H ∧
            dist (central G).val (central H).val * jac H < A₀ := by
  obtain ⟨A₀, hA₀, hshape⟩ := Surgery.Companion.shape
  refine ⟨A₀, hA₀, fun {c} hh => ?_⟩
  have hcexc : c ∈ exceptional := by
    rw [Periods.hidden_eq] at hh
    exact interior_subset hh
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp Periods.hidden_open c hh
  have hfree : ∀ H : ↑components, R₀ ≤ dist c (central H).val := by
    intro H
    by_contra hlt
    push Not at hlt
    have hmem : (central H).val ∈ Periods.hidden :=
      hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt))
    rw [Periods.hidden_eq] at hmem
    have hexc : (central H).val ∈ exceptional := interior_subset hmem
    exact LocalSize.no_zero hexc.2 (period H - 1) (central_hit H).hit
  refine ⟨R₀, hR₀, hfree, fun H hcollar => ?_⟩
  have helong : 2 * π ≤ jac H ^ 2 * volume.real H.val := by
    by_contra hlt
    push Not at hlt
    obtain ⟨G, _, hstep, _⟩ := Surgery.Companion.move hcexc.2 H hlt
    have hGge := hfree G
    linarith
  exact ⟨helong, hshape H helong⟩

/-- Original Theorem 5 (Upgraded Exact 5-Cell Reduction of `volume {c | InfiniteReturns c} = 0`). -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_blocks_cascade_doubling_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Visits.Low c A n → Contacts.gain c (n - 1) < δ) ∧
        (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Visits.Low c A n → ∀ H : ↑components, Cluster.Nearest c n H →
            ∃ G : ↑components, period G ≠ period H ∧ period G ≤ min n (2 * period H) ∧
              dist c (central G).val < (1 + δ) * dist c (central H).val) ∧
        (StrictInteriorMacroscopicWindowPeer c →
          ∃ (ε : ℝ) (U : ℕ → ↑components) (r : ℕ → ℝ),
            0 < ε ∧ Tendsto r atTop (𝓝 0) ∧ Tendsto (fun k => period (U k)) atTop atTop ∧
            (∃ᶠ k in atTop, 0 < r k ∧ 2 ≤ period (U k) ∧
              dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k ∧
              ε ≤ Contacts.gain c (period (U k) - 1)) ∧
            (∀ {η : ℝ}, 0 < η → ∀ᶠ k in atTop, 0 < r k →
              dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
              ∃ G : ↑components, period G = 2 * period (U k) ∧
                dist (central G).val (central (Contacts.closest c (period (U k) - 1))).val <
                  η * Contacts.proximity c (period (U k) - 1)))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Visits.Low c A n → ∀ H : ↑components, Cluster.Nearest c n H →
            ∃ G : ↑components, period G ≠ period H ∧ period G ≤ min n (2 * period H) ∧
              dist c (central G).val < (1 + δ) * dist c (central H).val)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Visits.Low c A n → ∀ H : ↑components, Cluster.Nearest c n H →
            ∃ G : ↑components, period G ≠ period H ∧ period G ≤ min n (2 * period H) ∧
              dist c (central G).val < (1 + δ) * dist c (central H).val)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {C A : ℝ}, 1 ≤ C → 1 ≤ A →
          ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
            A * ((n / period H : ℕ) : ℝ) <
              (Cluster.mass n (Surgery.Crowd.window c C n H) : ℝ)) ∧
        (∃ A₀ R₀ : ℝ, 0 < A₀ ∧ 0 < R₀ ∧ (∀ H : ↑components, R₀ ≤ dist c (central H).val) ∧
          ∀ H : ↑components, dist c (central H).val < R₀ + 1 / (32768 * jac H) →
            2 * π ≤ jac H ^ 2 * volume.real H.val ∧
            ∃ G : ↑components, G ≠ H ∧ period G ≤ period H ∧
              dist (central G).val (central H).val * jac H < A₀)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        (∀ {C A : ℝ}, 1 ≤ C → 1 ≤ A →
          ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
            A * ((n / period H : ℕ) : ℝ) <
              (Cluster.mass n (Surgery.Crowd.window c C n H) : ℝ)) ∧
        (∃ A₀ R₀ : ℝ, 0 < A₀ ∧ 0 < R₀ ∧ (∀ H : ↑components, R₀ ≤ dist c (central H).val) ∧
          ∀ H : ↑components, dist c (central H).val < R₀ + 1 / (32768 * jac H) →
            2 * π ≤ jac H ^ 2 * volume.real H.val ∧
            ∃ G : ↑components, G ≠ H ∧ period G ≤ period H ∧
              dist (central G).val (central H).val * jac H < A₀)} = 0 := by
  have hbase := volume_infiniteReturns_eq_zero_iff_fivefold_finiteSheet_gain_low_cells
  obtain ⟨A₀, hA₀, hcollar⟩ := hidden_boundary_collar_forces_elongated_companion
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
      rcases hc with ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, hdyn, _, hgain, _⟩
      have hdbl := (not_ample_fixed_gain_forces_exact_period_doubling_and_strictInterior_doubling
        hinf.exceptional_mem hnotA).2
      exact ⟨hinf, hrem, hpeer, hmac, hsplit, hthick, hzd, hzf, hgm, hnotA, hdyn, hgain,
        fun hA hδ => Surgery.Cascade.two hinf.exceptional_mem hnotA hA hδ, hdbl⟩
    · refine measure_mono_null (fun c hc => ?_) h2
      rcases hc with ⟨hinf, hrem, hpeer, hmic, hzd, hnotA, _⟩
      exact ⟨hinf, hrem, hpeer, hmic, hzd, hnotA,
        fun hA hδ => Surgery.Cascade.two hinf.exceptional_mem hnotA hA hδ⟩
    · refine measure_mono_null (fun c hc => ?_) h3
      rcases hc with ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvl2, hmssc, hzd, hnhsc, hnpmsa, hnotA,
        fun hA hδ => Surgery.Cascade.two hinf.exceptional_mem hnotA hA hδ⟩
    · refine measure_mono_null (fun c hc => ?_) h4
      rcases hc with ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hmass⟩
      obtain ⟨R₀, hR₀, hfree, hcol⟩ := hcollar hh
      exact ⟨hinf, hh, hpeer, hmic, hzd, hnotA, hsub, hnr, hne, hmass,
        ⟨A₀, R₀, hA₀, hR₀, hfree, hcol⟩⟩
    · refine measure_mono_null (fun c hc => ?_) h5
      rcases hc with ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne, hmass⟩
      obtain ⟨R₀, hR₀, hfree, hcol⟩ := hcollar hh
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hsub, hnr, hne, hmass,
        ⟨A₀, R₀, hA₀, hR₀, hfree, hcol⟩⟩

end
end MandelbrotArea.QuadTransferKoebeBlocksCascadeDoublingBridge
