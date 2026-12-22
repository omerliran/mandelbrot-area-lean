module

public import MandelbrotArea.QuadTransferKoebeHiddenAnnularShellBridge
public import MandelbrotArea.QuadTransferBarrierWeightInverseMassBridge
public import MandelbrotArea.QuadTransferHalfBReturnPinchBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 144: Uniform Sub-Disk Dynamical-Ratio & Signed-Prefix Shift Collapse, Half-A Cubic Pinch & Two-Sided Annular Pigeonhole Sandwich, Half-B Super-Logarithmic Barrier Lock on `Periods.hidden`, and Cell 2 Quantitative Score-Blowup & Half-Split Lock

Building directly on Pass 143 (`QuadTransferKoebeHiddenAnnularShellBridge.lean`):

1. **Original Theorem 1 (`hidden_return_subdisk_dyn_ratio_and_prefix_shift_collapse`):**
   Upgrades Pass 143's `C¹` sub-disk return collapse on `Periods.hidden` to full uniform
   post-return dynamical-derivative ratio and normalized signed-prefix convergence on every
   compact sub-disk `closedBall c r` (`0 < r < R₀`): for every `j : ℕ`,
   - `dyn w (n k + 1 + j) / dyn w (n k + 1) → dyn w j`,
   - `dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹ → 0`, and
   - `dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 2 + j), (dyn w t)⁻¹ → ∑ t ∈ Finset.range (j + 1), (dyn w t)⁻¹`
   uniformly on `closedBall c r`.

2. **Original Theorem 2 (`hidden_halfA_annular_pigeonhole_cubic_pinch_sandwich`):**
   Fuses `annular_mass` pigeonhole with Pass 141's quadratic derivative squeeze on Half-A
   `Periods.hidden ∩ InfiniteReturns`: upgrades Pass 143's annular squeeze to the cubic
   `O(ρ^(3/2))` pinch `‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤ (512 / R₀ ^ 2) * ρ ^ 3` and
   `‖dyn c (i + 1) * S_{i+1} - 1‖ ^ 2 ≤ (512 / R₀ ^ 2) * ρ ^ 3` for every `i ∈ J`, together
   with a simultaneous pigeonhole index `i ∈ J` satisfying the two-sided sandwiches
   `η ≤ ‖dyn c (i + 1)‖ < J.card / C₀`, `η / (2 * ρ) ≤ ‖dyn c i‖ < J.card / (C₀ * ρ)`,
   and `C₀ / (2 * J.card) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖`.

3. **Original Theorem 3 (`hidden_halfB_superlog_barrier_and_pinch_dichotomy`):**
   Upgrades Pass 143's fixed-constant Half-B `Surgery.Barrier.total` floor on
   `Periods.hidden ∩ InfiniteReturns` to arbitrary-constant super-logarithmic growth
   `t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B` for every
   `t > 0`, paired with the rational-pinch / orbit-collision descent dichotomy and its
   eventual elementary `¬Ample` obstruction.

4. **Original Theorem 4 (`microscopicWindowPeer_score_blowup_and_half_split_lock`):**
   Strengthens Cell 2 (`remainingBoundary ∩ HasFixedScalePeer ∩ MicroscopicWindowPeer ∩
   ZeroAttractingDensity ∩ ¬Ample`) with quantitative window-score blowup
   `16 * (r k * jac (U k)) ^ 2 ≤ score c (U k) → ∞`, satellite ratio & `Perturbation.localTotal`
   lock, paired Koebe density decay, and the pointwise Half-A annular pigeonhole sandwich vs
   Half-B super-logarithmic `Surgery.Barrier.total` split.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_dyn_prefix_pigeonhole_cells`):**
   Upgrades Pass 143's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   with the new Cell 2 quantitative score-blowup / Half-split lock and Cells 4–5 cubic pinch /
   pigeonhole sandwich (Half A) and super-logarithmic barrier (Half B) locks.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenDynPrefixPigeonholeBridge

noncomputable section

open scoped Topology Real ENNReal Classical
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Expansion
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Surgery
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
open MandelbrotArea.QuadTransferKoebeHiddenCauchyPrefixBridge
open MandelbrotArea.QuadTransferKoebeHiddenSqueezeWeightBridge
open MandelbrotArea.QuadTransferKoebeHiddenNonSummableBarrierBridge
open MandelbrotArea.QuadTransferKoebeHiddenAnnularShellBridge

private lemma continuous_critical_local : ∀ t : ℕ, Continuous (critical t)
  | 0 => continuous_id
  | t + 1 => by
      have hfun : critical (t + 1) = fun w : ℂ => (critical t w) ^ 2 + w := by
        ext w; rfl
      rw [hfun]
      exact ((continuous_critical_local t).pow 2).add continuous_id

private lemma continuous_dyn_local : ∀ t : ℕ, Continuous (fun w : ℂ => dyn w t)
  | 0 => continuous_const
  | t + 1 => by
      have hfun : (fun w : ℂ => dyn w (t + 1)) = fun w : ℂ => 2 * critical t w * dyn w t := by
        ext w; exact dyn_succ w t
      rw [hfun]
      exact (continuous_const.mul (continuous_critical_local t)).mul (continuous_dyn_local t)

private lemma dyn_ne_zero_of_critical_ne_zero {w : ℂ} (hcrit : ∀ m : ℕ, critical m w ≠ 0) :
    ∀ m : ℕ, dyn w m ≠ 0
  | 0 => by change (1 : ℂ) ≠ 0; norm_num
  | m + 1 => by
      rw [dyn_succ]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (hcrit m))
        (dyn_ne_zero_of_critical_ne_zero hcrit m)

private lemma dyn_ratio_uniform_collapse
    {c : ℂ} (hh : c ∈ Periods.hidden) {n : ℕ → ℕ}
    (hcrit_zero : Tendsto (fun k => critical (n k) c) atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Metric.infDist c Mᶜ) :
    ∀ j : ℕ, ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖dyn w (n k + 1 + j) / dyn w (n k + 1) - dyn w j‖ < ε := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hsub_ball : closedBall c r ⊆ ball c (Metric.infDist c Mᶜ) :=
    closedBall_subset_ball hr
  have hdyn_ne : ∀ w ∈ closedBall c r, ∀ m : ℕ, dyn w m ≠ 0 := fun w hw =>
    dyn_ne_zero_of_critical_ne_zero (fun m => (hmax.2.2.1 w (hsub_ball hw) m).1)
  have hsub_crit := hidden_return_subdisk_all_iterate_deriv_collapse hh hcrit_zero hr0 hr
  have hcomp : IsCompact (closedBall c r) := isCompact_closedBall c r
  have hne : (closedBall c r).Nonempty := nonempty_closedBall.mpr hr0.le
  intro j
  induction j with
  | zero =>
      intro ε hε
      refine ⟨0, fun k _ w hw => ?_⟩
      have hdm : dyn w (n k + 1) ≠ 0 := hdyn_ne w hw (n k + 1)
      have h0 : dyn w 0 = 1 := rfl
      rw [Nat.add_zero, div_self hdm, h0, sub_self, norm_zero]
      exact hε
  | succ j ih =>
      intro ε hε
      obtain ⟨w₁, _, hw₁⟩ := hcomp.exists_isMaxOn hne (continuous_dyn_local j).norm.continuousOn
      obtain ⟨w₂, _, hw₂⟩ := hcomp.exists_isMaxOn hne (continuous_critical_local j).norm.continuousOn
      set M₁ : ℝ := ‖dyn w₁ j‖ + 1
      set M₂ : ℝ := 2 * ‖critical j w₂‖ + 1
      have hM₁_pos : 0 < M₁ := by positivity
      have hM₂_pos : 0 < M₂ := by positivity
      have hM₁_ge : ∀ w ∈ closedBall c r, ‖dyn w j‖ ≤ M₁ := fun w hw => by
        have := hw₁ hw; dsimp at this; linarith
      have hM₂_ge : ∀ w ∈ closedBall c r, 2 * ‖critical j w‖ ≤ M₂ := fun w hw => by
        have := hw₂ hw; dsimp at this; linarith
      have hδ₁ : 0 < min 1 (ε / (4 * M₂)) := lt_min one_pos (by positivity)
      have hδ₂ : 0 < ε / (4 * (M₁ + 1)) := by positivity
      obtain ⟨K₁, hK₁⟩ := ih (min 1 (ε / (4 * M₂))) hδ₁
      obtain ⟨K₂, hK₂⟩ := hsub_crit j (ε / (4 * (M₁ + 1))) hδ₂
      refine ⟨max K₁ K₂, fun k hk w hw => ?_⟩
      have hk1 : k ≥ K₁ := (le_max_left _ _).trans hk
      have hk2 : k ≥ K₂ := (le_max_right _ _).trans hk
      have hstep : dyn w (n k + 1 + (j + 1)) / dyn w (n k + 1) =
          (dyn w (n k + 1 + j) / dyn w (n k + 1)) * (2 * critical (n k + 1 + j) w) := by
        have hidx : n k + 1 + (j + 1) = (n k + 1 + j) + 1 := by omega
        rw [hidx, dyn_succ]; ring
      have hstep0 : dyn w (j + 1) = dyn w j * (2 * critical j w) := by
        rw [dyn_succ]; ring
      rw [hstep, hstep0]
      set A := dyn w (n k + 1 + j) / dyn w (n k + 1)
      set B := dyn w j
      set X := 2 * critical (n k + 1 + j) w
      set Y := 2 * critical j w
      have hsplit : A * X - B * Y = A * (X - Y) + (A - B) * Y := by ring
      rw [hsplit]
      have hAB : ‖A - B‖ < min 1 (ε / (4 * M₂)) := hK₁ k hk1 w hw
      have hAB1 : ‖A - B‖ < 1 := lt_of_lt_of_le hAB (min_le_left _ _)
      have hABε : ‖A - B‖ < ε / (4 * M₂) := lt_of_lt_of_le hAB (min_le_right _ _)
      have hA_le : ‖A‖ ≤ M₁ + 1 := by
        have htri : ‖A‖ ≤ ‖A - B‖ + ‖B‖ := by
          have := norm_add_le (A - B) B; simpa using this
        linarith [hM₁_ge w hw]
      have hXY : ‖X - Y‖ < ε / (2 * (M₁ + 1)) := by
        have hcd := (hK₂ k hk2 w hw).1
        have hsub : X - Y = 2 * (critical (n k + 1 + j) w - critical j w) := by ring
        rw [hsub, norm_mul, Complex.norm_ofNat]
        have : 2 * ‖critical (n k + 1 + j) w - critical j w‖ < 2 * (ε / (4 * (M₁ + 1))) :=
          mul_lt_mul_of_pos_left hcd two_pos
        have hEq : 2 * (ε / (4 * (M₁ + 1))) = ε / (2 * (M₁ + 1)) := by
          field_simp [hM₁_pos.ne']; ring
        linarith
      have hY_le : ‖Y‖ ≤ M₂ := by
        change ‖2 * critical j w‖ ≤ M₂
        rw [norm_mul, Complex.norm_ofNat]
        exact hM₂_ge w hw
      have hterm1 : ‖A * (X - Y)‖ < ε / 2 := by
        rw [norm_mul]
        calc ‖A‖ * ‖X - Y‖
            ≤ (M₁ + 1) * ‖X - Y‖ := mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)
          _ < (M₁ + 1) * (ε / (2 * (M₁ + 1))) := mul_lt_mul_of_pos_left hXY (by positivity)
          _ = ε / 2 := by field_simp [show (M₁ + 1 : ℝ) ≠ 0 by positivity]
      have hterm2 : ‖(A - B) * Y‖ < ε / 2 := by
        rw [norm_mul]
        calc ‖A - B‖ * ‖Y‖
            ≤ ‖A - B‖ * M₂ := mul_le_mul_of_nonneg_left hY_le (norm_nonneg _)
          _ < (ε / (4 * M₂)) * M₂ := mul_lt_mul_of_pos_right hABε hM₂_pos
          _ = ε / 4 := by field_simp [hM₂_pos.ne']
          _ < ε / 2 := by linarith
      calc ‖A * (X - Y) + (A - B) * Y‖
          ≤ ‖A * (X - Y)‖ + ‖(A - B) * Y‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
        _ = ε := by ring

/-- **Original Theorem 1 (Cells 4 & 5 — Uniform Sub-Disk Dynamical-Ratio & Normalized Signed-Prefix
Shift Collapse on `Periods.hidden`):**
Along any return sequence `critical (n k) c → 0` at `c ∈ Periods.hidden`, on every compact
sub-disk `closedBall c r` (`0 < r < Metric.infDist c Mᶜ`), for every post-return iterate `j : ℕ`:
1. `dyn w (n k + 1 + j) / dyn w (n k + 1) → dyn w j` uniformly on `closedBall c r`;
2. `dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹ → 0` uniformly on `closedBall c r`;
3. `dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 2 + j), (dyn w t)⁻¹ → ∑ t ∈ Finset.range (j + 1), (dyn w t)⁻¹`
   uniformly on `closedBall c r`. -/
public theorem hidden_return_subdisk_dyn_ratio_and_prefix_shift_collapse
    {c : ℂ} (hh : c ∈ Periods.hidden) {n : ℕ → ℕ}
    (hcrit_zero : Tendsto (fun k => critical (n k) c) atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Metric.infDist c Mᶜ) :
    ∀ j : ℕ, ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖dyn w (n k + 1 + j) / dyn w (n k + 1) - dyn w j‖ < ε ∧
      ‖dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹‖ < ε ∧
      ‖dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 2 + j), (dyn w t)⁻¹ -
        ∑ t ∈ Finset.range (j + 1), (dyn w t)⁻¹‖ < ε := by
  set R₀ := Metric.infDist c Mᶜ
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hsub_ball : closedBall c r ⊆ ball c R₀ := closedBall_subset_ball hr
  have hdyn_ne : ∀ w ∈ closedBall c r, ∀ m : ℕ, dyn w m ≠ 0 := fun w hw =>
    dyn_ne_zero_of_critical_ne_zero (fun m => (hmax.2.2.1 w (hsub_ball hw) m).1)
  have hRgap : 0 < R₀ - r := by linarith
  have hinf_ge : ∀ w ∈ closedBall c r, R₀ - r ≤ Metric.infDist w Mᶜ := by
    intro w hw
    have hlip := Metric.infDist_le_infDist_add_dist (x := c) (y := w) (s := Mᶜ)
    have hdw : dist c w ≤ r := by simpa [Metric.mem_closedBall, dist_comm] using hw
    linarith
  have hsub_crit0 := (hidden_deep_return_uniform_subdisk_collapse hh hcrit_zero hr0 hr).1
  have hratio := dyn_ratio_uniform_collapse hh hcrit_zero hr0 hr
  have hcomp : IsCompact (closedBall c r) := isCompact_closedBall c r
  have hne : (closedBall c r).Nonempty := nonempty_closedBall.mpr hr0.le
  -- Uniform collapse of the residue term dyn w (n k + 1) * S_{n k}(w) → 0
  have hres : ∀ η > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹‖ < η := by
    intro η hη
    have hδ : 0 < η * (R₀ - r) / 4 := by positivity
    obtain ⟨K, hK⟩ := hsub_crit0 (η * (R₀ - r) / 4) hδ
    refine ⟨K, fun k hk w hw => ?_⟩
    have hw_hid : w ∈ Periods.hidden := hmax.2.1 (hsub_ball hw)
    have hdn_ne : dyn w (n k) ≠ 0 := hdyn_ne w hw (n k)
    have hderiv_eq : dyn w (n k) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹ =
        deriv (critical (n k)) w := by
      have hrw := ratio_up_to hdn_ne
      calc dyn w (n k) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹
          = dyn w (n k) * (deriv (critical (n k)) w / dyn w (n k)) := by rw [hrw]
        _ = deriv (critical (n k)) w := mul_div_cancel₀ _ hdn_ne
    have hprod_eq : dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹ =
        2 * critical (n k) w * deriv (critical (n k)) w := by
      rw [dyn_succ, mul_assoc, hderiv_eq]
    have hderiv_bd : ‖deriv (critical (n k)) w‖ ≤ 2 / (R₀ - r) := by
      have hcauchy := (hidden_uniform_cauchy_all_orders_and_subexponential hw_hid).2.1 (n k)
      exact hcauchy.trans (div_le_div_of_nonneg_left (by norm_num) hRgap (hinf_ge w hw))
    have hcw : ‖critical (n k) w‖ < η * (R₀ - r) / 4 := hK k hk w hw
    rw [hprod_eq, norm_mul, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖critical (n k) w‖ * ‖deriv (critical (n k)) w‖
        ≤ 2 * ‖critical (n k) w‖ * (2 / (R₀ - r)) :=
          mul_le_mul_of_nonneg_left hderiv_bd (by positivity)
      _ < 2 * (η * (R₀ - r) / 4) * (2 / (R₀ - r)) := by
          have hpos : 0 < 2 / (R₀ - r) := by positivity
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcw two_pos) hpos
      _ = η := by field_simp [hRgap.ne']; ring
  -- Uniform collapse of each inverse ratio (dyn w (n k + 1 + t) / dyn w (n k + 1))⁻¹ → (dyn w t)⁻¹
  have hinv_ratio : ∀ t : ℕ, ∀ η > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖(dyn w (n k + 1 + t) / dyn w (n k + 1))⁻¹ - (dyn w t)⁻¹‖ < η := by
    intro t η hη
    obtain ⟨w₀, hw₀_mem, hw₀⟩ := hcomp.exists_isMinOn hne (continuous_dyn_local t).norm.continuousOn
    set δ₀ : ℝ := ‖dyn w₀ t‖
    have hδ₀_pos : 0 < δ₀ := norm_pos_iff.mpr (hdyn_ne w₀ hw₀_mem t)
    have hδ₀_le : ∀ w ∈ closedBall c r, δ₀ ≤ ‖dyn w t‖ := fun w hw => hw₀ hw
    have hδ : 0 < min (δ₀ / 2) (η * δ₀ ^ 2 / 2) := lt_min (by positivity) (by positivity)
    obtain ⟨K, hK⟩ := hratio t (min (δ₀ / 2) (η * δ₀ ^ 2 / 2)) hδ
    refine ⟨K, fun k hk w hw => ?_⟩
    set A := dyn w (n k + 1 + t) / dyn w (n k + 1)
    set B := dyn w t
    have hAB := hK k hk w hw
    have hAB1 : ‖A - B‖ < δ₀ / 2 := lt_of_lt_of_le hAB (min_le_left _ _)
    have hAB2 : ‖A - B‖ < η * δ₀ ^ 2 / 2 := lt_of_lt_of_le hAB (min_le_right _ _)
    have hB_ge : δ₀ ≤ ‖B‖ := hδ₀_le w hw
    have hA_ge : δ₀ / 2 < ‖A‖ := by
      have htri : ‖B‖ ≤ ‖A - B‖ + ‖A‖ := by
        have h1 : ‖B‖ ≤ ‖B - A‖ + ‖A‖ := by
          have := norm_add_le (B - A) A; simpa [sub_add_cancel] using this
        rwa [norm_sub_rev] at h1
      linarith
    have hA_ne : A ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hA_ge)
    have hB_ne : B ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ₀_pos hB_ge)
    have hsub : A⁻¹ - B⁻¹ = (B - A) / (A * B) := by field_simp [hA_ne, hB_ne]
    rw [hsub, norm_div, norm_mul, norm_sub_rev]
    have hden_gt : δ₀ ^ 2 / 2 < ‖A‖ * ‖B‖ := by
      calc δ₀ ^ 2 / 2 = (δ₀ / 2) * δ₀ := by ring
        _ < ‖A‖ * δ₀ := mul_lt_mul_of_pos_right hA_ge hδ₀_pos
        _ ≤ ‖A‖ * ‖B‖ := mul_le_mul_of_nonneg_left hB_ge (norm_nonneg _)
    have hden_pos : 0 < ‖A‖ * ‖B‖ := lt_trans (by positivity) hden_gt
    rw [div_lt_iff₀ hden_pos]
    calc ‖A - B‖ < η * (δ₀ ^ 2 / 2) := by linarith
      _ < η * (‖A‖ * ‖B‖) := mul_lt_mul_of_pos_left hden_gt hη
  -- Sum over t ∈ range (j + 1)
  have hsum_inv : ∀ j : ℕ, ∀ η > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖∑ t ∈ Finset.range (j + 1), (dyn w (n k + 1 + t) / dyn w (n k + 1))⁻¹ -
        ∑ t ∈ Finset.range (j + 1), (dyn w t)⁻¹‖ < η := by
    intro j
    induction j with
    | zero =>
        intro η hη
        obtain ⟨K, hK⟩ := hinv_ratio 0 η hη
        refine ⟨K, fun k hk w hw => by simpa using hK k hk w hw⟩
    | succ j ih =>
        intro η hη
        obtain ⟨K₁, hK₁⟩ := ih (η / 2) (half_pos hη)
        obtain ⟨K₂, hK₂⟩ := hinv_ratio (j + 1) (η / 2) (half_pos hη)
        refine ⟨max K₁ K₂, fun k hk w hw => ?_⟩
        rw [Finset.sum_range_succ (f := fun t => (dyn w (n k + 1 + t) / dyn w (n k + 1))⁻¹) (j + 1),
            Finset.sum_range_succ (f := fun t => (dyn w t)⁻¹) (j + 1)]
        have h1 := hK₁ k ((le_max_left _ _).trans hk) w hw
        have h2 := hK₂ k ((le_max_right _ _).trans hk) w hw
        have hre : (∑ t ∈ Finset.range (j + 1), (dyn w (n k + 1 + t) / dyn w (n k + 1))⁻¹ +
              (dyn w (n k + 1 + (j + 1)) / dyn w (n k + 1))⁻¹) -
            (∑ t ∈ Finset.range (j + 1), (dyn w t)⁻¹ + (dyn w (j + 1))⁻¹) =
            (∑ t ∈ Finset.range (j + 1), (dyn w (n k + 1 + t) / dyn w (n k + 1))⁻¹ -
              ∑ t ∈ Finset.range (j + 1), (dyn w t)⁻¹) +
            ((dyn w (n k + 1 + (j + 1)) / dyn w (n k + 1))⁻¹ - (dyn w (j + 1))⁻¹) := by ring
        rw [hre]
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ < η / 2 + η / 2 := add_lt_add h1 h2
          _ = η := by ring
  -- Assemble all three uniform bounds
  intro j ε hε
  obtain ⟨K₁, hK₁⟩ := hratio j ε hε
  obtain ⟨K₂, hK₂⟩ := hres (ε / 2) (half_pos hε)
  obtain ⟨K₃, hK₃⟩ := hsum_inv j (ε / 2) (half_pos hε)
  refine ⟨max K₁ (max K₂ K₃), fun k hk w hw => ?_⟩
  have hk1 : k ≥ K₁ := (le_max_left _ _).trans hk
  have hk2 : k ≥ K₂ := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk3 : k ≥ K₃ := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hdm : dyn w (n k + 1) ≠ 0 := hdyn_ne w hw (n k + 1)
  have hres_k := hK₂ k hk2 w hw
  have hsum_split :
      dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 2 + j), (dyn w t)⁻¹ =
        dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹ +
        ∑ t ∈ Finset.range (j + 1), (dyn w (n k + 1 + t) / dyn w (n k + 1))⁻¹ := by
    have hidx : n k + 2 + j = (n k + 1) + (j + 1) := by omega
    rw [hidx, Finset.sum_range_add, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hdt : dyn w (n k + 1 + t) ≠ 0 := hdyn_ne w hw (n k + 1 + t)
    field_simp [hdm, hdt]
  refine ⟨hK₁ k hk1 w hw, lt_trans hres_k (half_lt_self hε), ?_⟩
  rw [hsum_split]
  have hre : (dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹ +
        ∑ t ∈ Finset.range (j + 1), (dyn w (n k + 1 + t) / dyn w (n k + 1))⁻¹) -
      ∑ t ∈ Finset.range (j + 1), (dyn w t)⁻¹ =
      dyn w (n k + 1) * ∑ t ∈ Finset.range (n k + 1), (dyn w t)⁻¹ +
      (∑ t ∈ Finset.range (j + 1), (dyn w (n k + 1 + t) / dyn w (n k + 1))⁻¹ -
        ∑ t ∈ Finset.range (j + 1), (dyn w t)⁻¹) := by ring
  rw [hre]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hres_k (hK₃ k hk3 w hw)
    _ = ε := by ring

/-- **Original Theorem 2 (Cells 4 & 5 — Half-A Cubic `deriv`-Pinch & Simultaneous Two-Sided
Annular Pigeonhole Sandwich on `Periods.hidden ∩ InfiniteReturns`):** -/
public theorem hidden_halfA_annular_pigeonhole_cubic_pinch_sandwich :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {c : ℂ} {η : ℝ},
      c ∈ Periods.hidden → Renorm.InfiniteReturns c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
      ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
          C₀ * η < (J.card : ℝ) ∧
          (∀ i ∈ J, N ≤ i ∧ Eligible c i ∧ ρ / 2 < ‖critical i c‖ ∧
            ‖critical i c‖ ≤ ρ ∧ η / (2 * ρ) ≤ ‖dyn c i‖ ∧
            ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤ (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3 ∧
            ‖dyn c (i + 1) * (∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹) - 1‖ ^ 2 ≤
              (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3 ∧
            ‖∑ t ∈ Finset.range (i + 1), (dyn c t)⁻¹‖ ^ 2 ≤
              (512 / (Metric.infDist c Mᶜ * η) ^ 2) * ρ ^ 3 ∧
            1 / 2 ≤ ‖deriv (critical (i + 1)) c‖ ∧
            1 / 2 ≤ ‖dyn c (i + 1)‖ * ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖) ∧
          (∃ i ∈ J,
            η ≤ ‖dyn c (i + 1)‖ ∧ ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
            η / (2 * ρ) ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
            C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖) := by
  obtain ⟨C₀, hC₀, hann⟩ := annular_mass
  refine ⟨C₀, hC₀, fun {c η} hh hinf hη hlower N {δ} hδ => ?_⟩
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  set R₀ := Metric.infDist c Mᶜ
  have hR₀ : 0 < R₀ := hmax.1
  have hδ' : 0 < min δ (R₀ / 8) := lt_min hδ (by positivity)
  obtain ⟨r, hr, hrδ', havoid⟩ := avoid_finite hinf hδ' (Finset.range N)
  obtain ⟨ρ, hρ, hρr, J, hJ, hsum⟩ := hann c hinf r hr
  have hρle : ρ ≤ min δ (R₀ / 8) := hρr.trans hrδ'
  have hcard : C₀ * η < (J.card : ℝ) := by
    have hle : ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖ ≤ (J.card : ℝ) * η⁻¹ := by
      calc ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖
          ≤ ∑ _i ∈ J, η⁻¹ := Finset.sum_le_sum fun i _ => by
            rw [norm_inv]; exact inv_anti₀ hη (hlower (i + 1))
        _ = (J.card : ℝ) * η⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_lt_mul_of_pos_right (hsum.trans_le hle) hη
    rwa [mul_assoc, inv_mul_cancel₀ hη.ne', mul_one] at hmul
  have hJne : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hcard
    exact (mul_pos hC₀ hη).not_ge hcard.le
  have hcard_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJne.card_pos
  have hsq := hidden_zero_free_deriv_squeeze_and_succ_transversality hh
  have hall : ∀ i ∈ J, N ≤ i ∧ Eligible c i ∧ ρ / 2 < ‖critical i c‖ ∧
      ‖critical i c‖ ≤ ρ ∧ η / (2 * ρ) ≤ ‖dyn c i‖ ∧
      ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤ (512 / R₀ ^ 2) * ρ ^ 3 ∧
      ‖dyn c (i + 1) * (∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹) - 1‖ ^ 2 ≤
        (512 / R₀ ^ 2) * ρ ^ 3 ∧
      ‖∑ t ∈ Finset.range (i + 1), (dyn c t)⁻¹‖ ^ 2 ≤ (512 / (R₀ * η) ^ 2) * ρ ^ 3 ∧
      1 / 2 ≤ ‖deriv (critical (i + 1)) c‖ ∧
      1 / 2 ≤ ‖dyn c (i + 1)‖ * ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖ := by
    intro i hi
    obtain ⟨hel, hlo, hhi⟩ := hJ i hi
    have hN : N ≤ i := by
      by_contra hlt
      exact (havoid i (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))).not_ge (hhi.trans hρr)
    have hdyn_lb : η / (2 * ρ) ≤ ‖dyn c i‖ := by
      have hsucc : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
        rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
      have h1 : η ≤ 2 * ρ * ‖dyn c i‖ := by
        calc η ≤ ‖dyn c (i + 1)‖ := hlower (i + 1)
          _ = 2 * ‖critical i c‖ * ‖dyn c i‖ := hsucc
          _ ≤ 2 * ρ * ‖dyn c i‖ := by nlinarith [norm_nonneg (dyn c i)]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hcrit_small : ‖critical i c‖ ≤ R₀ / 8 := hhi.trans (hρle.trans (min_le_right _ _))
    have hsucc := hsq.2.2.1 i hcrit_small
    have hderiv_sq := hsq.1 i
    have hpref_sq := hsq.2.1 i
    have hpinch : ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤ (512 / R₀ ^ 2) * ρ ^ 3 := by
      have hsub : deriv (critical (i + 1)) c - 1 = 2 * critical i c * deriv (critical i) c := by
        rw [param_succ c i]; ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_ofNat]
      have hsq_eq : (2 * ‖critical i c‖ * ‖deriv (critical i) c‖) ^ 2 =
          4 * ‖critical i c‖ ^ 2 * ‖deriv (critical i) c‖ ^ 2 := by ring
      rw [hsq_eq]
      calc 4 * ‖critical i c‖ ^ 2 * ‖deriv (critical i) c‖ ^ 2
          ≤ 4 * ρ ^ 2 * ((128 / R₀ ^ 2) * ρ) := by
            have hc2 : ‖critical i c‖ ^ 2 ≤ ρ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hhi 2
            have hd2 : ‖deriv (critical i) c‖ ^ 2 ≤ (128 / R₀ ^ 2) * ρ :=
              hderiv_sq.trans (mul_le_mul_of_nonneg_left hhi (by positivity))
            have h1 := mul_le_mul hc2 hd2 (sq_nonneg _) (sq_nonneg _)
            nlinarith
        _ = (512 / R₀ ^ 2) * ρ ^ 3 := by ring
    have hdyn_S_eq : dyn c (i + 1) * ∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹ =
        deriv (critical (i + 1)) c := by
      have hne1 : dyn c (i + 1) ≠ 0 := hinf.nonzero (i + 1)
      calc dyn c (i + 1) * ∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹
          = dyn c (i + 1) * (deriv (critical (i + 1)) c / dyn c (i + 1)) := by
            rw [ratio_up_to hne1]
        _ = deriv (critical (i + 1)) c := mul_div_cancel₀ _ hne1
    have hpinch_S : ‖dyn c (i + 1) * (∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹) - 1‖ ^ 2 ≤
        (512 / R₀ ^ 2) * ρ ^ 3 := by
      rw [hdyn_S_eq]; exact hpinch
    have hsum_sq : ‖∑ t ∈ Finset.range (i + 1), (dyn c t)⁻¹‖ ^ 2 ≤ (512 / (R₀ * η) ^ 2) * ρ ^ 3 := by
      have hdyn_sq : (η / (2 * ρ)) ^ 2 ≤ ‖dyn c i‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdyn_lb 2
      have h1 : (η / (2 * ρ)) ^ 2 * ‖∑ t ∈ Finset.range (i + 1), (dyn c t)⁻¹‖ ^ 2 ≤
          (128 / R₀ ^ 2) * ρ := by
        calc (η / (2 * ρ)) ^ 2 * ‖∑ t ∈ Finset.range (i + 1), (dyn c t)⁻¹‖ ^ 2
            ≤ ‖dyn c i‖ ^ 2 * ‖∑ t ∈ Finset.range (i + 1), (dyn c t)⁻¹‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hdyn_sq (sq_nonneg _)
          _ ≤ (128 / R₀ ^ 2) * ‖critical i c‖ := hpref_sq
          _ ≤ (128 / R₀ ^ 2) * ρ := mul_le_mul_of_nonneg_left hhi (by positivity)
      have hpos : 0 < (η / (2 * ρ)) ^ 2 := by positivity
      have hdiv := (le_div_iff₀' hpos).mpr h1
      have hEq : (128 / R₀ ^ 2) * ρ / (η / (2 * ρ)) ^ 2 = (512 / (R₀ * η) ^ 2) * ρ ^ 3 := by
        field_simp [hR₀.ne', hη.ne', hρ.ne']; ring
      linarith
    exact ⟨hN, hel, hlo, hhi, hdyn_lb, hpinch, hpinch_S, hsum_sq, hsucc.1, hsucc.2⟩
  -- Pigeonhole index i ∈ J
  have hex : ∃ i ∈ J, C₀ / (J.card : ℝ) < ‖(dyn c (i + 1))⁻¹‖ := by
    by_contra hall_le
    push Not at hall_le
    have hle : ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖ ≤ C₀ := by
      calc ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖
          ≤ ∑ _i ∈ J, C₀ / (J.card : ℝ) := Finset.sum_le_sum hall_le
        _ = (J.card : ℝ) * (C₀ / (J.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = C₀ := mul_div_cancel₀ C₀ hcard_pos.ne'
    exact hsum.not_ge hle
  obtain ⟨i, hiJ, hi_gt⟩ := hex
  have hi_props := hall i hiJ
  have hd1_pos : 0 < ‖dyn c (i + 1)‖ := lt_of_lt_of_le hη (hlower (i + 1))
  have hd1_lt : ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ := by
    rw [norm_inv] at hi_gt
    have h1 := (div_lt_iff₀ hcard_pos).mp hi_gt
    have h2 : C₀ * ‖dyn c (i + 1)‖ < (J.card : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right h1 hd1_pos
      have hR : ‖dyn c (i + 1)‖⁻¹ * (J.card : ℝ) * ‖dyn c (i + 1)‖ = (J.card : ℝ) := by
        field_simp [hd1_pos.ne']
      linarith
    exact (lt_div_iff₀' hC₀).mpr h2
  have hdi_lt : ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) := by
    have hsucc : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
      rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
    have hlo : ρ / 2 < ‖critical i c‖ := hi_props.2.2.1
    have hdi_pos : 0 < ‖dyn c i‖ := lt_of_lt_of_le (by positivity) hi_props.2.2.2.2.1
    have h1 : ρ * ‖dyn c i‖ < ‖dyn c (i + 1)‖ := by
      rw [hsucc]
      have : 2 * (ρ / 2) * ‖dyn c i‖ < 2 * ‖critical i c‖ * ‖dyn c i‖ := by nlinarith
      linarith
    have h2 : ρ * ‖dyn c i‖ < (J.card : ℝ) / C₀ := lt_trans h1 hd1_lt
    have h3 : (C₀ * ρ) * ‖dyn c i‖ < (J.card : ℝ) := by
      have := (lt_div_iff₀ hC₀).mp h2
      linarith
    exact (lt_div_iff₀' (mul_pos hC₀ hρ)).mpr h3
  have hS_gt : C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖ := by
    have hhalf := hi_props.2.2.2.2.2.2.2.2.2
    have hS_pos : 0 < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖ := by
      by_contra hle
      push Not at hle
      have h0 : ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0, mul_zero] at hhalf
      linarith
    have h1 : (1 / 2 : ℝ) < ((J.card : ℝ) / C₀) * ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖ :=
      lt_of_le_of_lt hhalf (mul_lt_mul_of_pos_right hd1_lt hS_pos)
    have h2 : C₀ < 2 * (J.card : ℝ) * ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖ := by
      have hmul := mul_lt_mul_of_pos_left h1 (mul_pos two_pos hC₀)
      have hL : 2 * C₀ * (1 / 2 : ℝ) = C₀ := by ring
      have hR : 2 * C₀ * (((J.card : ℝ) / C₀) * ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖) =
          2 * (J.card : ℝ) * ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖ := by
        field_simp [hC₀.ne']
      linarith
    exact (div_lt_iff₀' (by positivity)).mpr h2
  exact ⟨ρ, hρ, hρle, J, hcard, hall, ⟨i, hiJ, hlower (i + 1), hd1_lt, hi_props.2.2.2.2.1, hdi_lt, hS_gt⟩⟩

/-- **Original Theorem 3 (Cells 4 & 5 — Half-B Arbitrary-Constant Super-Logarithmic
`Surgery.Barrier.total` Growth & Rational-Pinch Descent Dichotomy on `Periods.hidden ∩ InfiniteReturns`):** -/
public theorem hidden_halfB_superlog_barrier_and_pinch_dichotomy
    {c : ℂ} (hh : c ∈ Periods.hidden) (hinf : Renorm.InfiniteReturns c)
    (hB : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    (∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
      ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
        t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B) ∧
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ n' i : ℕ, i < n' ∧ n' ≤ n ∧
      ‖dyn c (n' + 1)‖ ≤ 1 / 28 ∧
      ((∃ j < n' - i, ‖critical j c - critical n' c‖ * ‖dyn c n'‖ < 1 / 78) ∨
        ((4 / 7 : ℝ) * ‖dyn c n'‖ < ‖dyn c i‖ ∧
          ‖dyn c i‖ < (27 / 4 : ℝ) * ‖dyn c n'‖ ∧
          1 / 28 < ‖dyn c (i + 1)‖ ∧ ‖dyn c (i + 1)‖ < 27 / 64))) ∧
    (∀ᶠ i : ℕ in atTop,
      1 / 28 < ‖dyn c (i + 1)‖ → ‖dyn c (i + 1)‖ < 27 / 64 →
        deriv (critical i) c = 0 ∨
        (0 < i ∧ ∃ k < i, ‖dyn c i‖ * ‖critical k c‖ ≤ 2 * (i : ℝ) * ‖critical i c‖ * ‖dyn c k‖) ∨
        (0 < i ∧ ∃ k < i, ‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2 ≤
          (27 / 8 : ℝ) * (i : ℝ) * ‖deriv (critical k) c‖ ^ 2)) := by
  have hna : ¬Ample c := (hidden_pointwise_not_ample_and_zero_attracting_density hh).1
  refine ⟨fun {C B t} hC hBpos ht =>
      low_barrier_total_log_growth_of_inf_dyn_zero_of_not_ample hinf hna hB hC ht hBpos,
    fun N => halfB_frequently_descent_rational_pinch_or_gap hinf hB N,
    not_ample_eventually_rational_pinch_elementary_obstruction hinf hna⟩

/-- **Original Theorem 4 (Cell 2 — Quantitative `MicroscopicWindowPeer` Score Blowup &
Pointwise Half-A Annular Pigeonhole vs Half-B Super-Logarithmic Barrier Lock):** -/
public theorem microscopicWindowPeer_score_blowup_and_half_split_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hrb : c ∈ remainingBoundary)
    (hpeer : HasFixedScalePeer c) (hmic : MicroscopicWindowPeer c)
    (hzd : ZeroAttractingDensity c) (hna : ¬Ample c) :
    (∃ (U D : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      (∀ᶠ k in atTop, 4 * r k ≤ dist c (central (U k)).val) ∧
      Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
      (∀ᶠ k in atTop, 16 * (r k * jac (U k)) ^ 2 ≤ score c (U k)) ∧
      Tendsto (fun k => score c (U k)) atTop atTop ∧
      Tendsto (fun k => dist c (central (D k)).val / dist c (central (U k)).val) atTop (𝓝 1) ∧
      Tendsto (fun k => Perturbation.localTotal (U k)) atTop
        (𝓝 (-2 * (volume.real attracting : ℂ)))) ∧
    (∃ (U' D' : ℕ → ↑components),
      Tendsto (fun k => dist c (central (U' k)).val) atTop (𝓝 0) ∧
      Tendsto (fun k => (score c (U' k))⁻¹ + (score c (D' k))⁻¹) atTop (𝓝 0)) ∧
    ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
          ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ J : Finset ℕ,
            C₀ * η < (J.card : ℝ) ∧
            ∃ i ∈ J, N ≤ i ∧ Eligible c i ∧ ρ / 2 < ‖critical i c‖ ∧
              ‖critical i c‖ ≤ ρ ∧ η / (2 * ρ) ≤ ‖dyn c i‖ ∧
              ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
              ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀) ∨
      ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
        ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
          ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
            t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) := by
  obtain ⟨U, D, r, hwin, hrjac, _hjac, _hper, _hr0, h4le, hD⟩ := hmic
  have hr_pos : ∀ᶠ k in atTop, 0 < r k := by
    filter_upwards [hrjac.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact pos_of_mul_pos_left hk (jac_pos (U k)).le
  have hscore_lb : ∀ᶠ k in atTop, 16 * (r k * jac (U k)) ^ 2 ≤ score c (U k) := by
    filter_upwards [hr_pos, h4le] with k hk h4k
    have hjac_pos : 0 < jac (U k) := jac_pos (U k)
    have hmul : 4 * (r k * jac (U k)) ≤ dist c (central (U k)).val * jac (U k) := by
      have := mul_le_mul_of_nonneg_right h4k hjac_pos.le
      linarith
    have hsq : (4 * (r k * jac (U k))) ^ 2 ≤ (dist c (central (U k)).val * jac (U k)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    have hscore_eq : score c (U k) = (dist c (central (U k)).val * jac (U k)) ^ 2 := by
      simp [score, sq]
    linarith
  have hscore_atTop : Tendsto (fun k => score c (U k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have hEv : ∀ᶠ k in atTop, max 1 (|M|) ≤ r k * jac (U k) :=
      hrjac.eventually (eventually_ge_atTop (max 1 (|M|)))
    obtain ⟨K, hK⟩ := (hEv.and hscore_lb).exists_forall_of_atTop
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨hge, hsc⟩ := hK k hk
    have hge1 : 1 ≤ r k * jac (U k) := (le_max_left _ _).trans hge
    have hgeM : M ≤ r k * jac (U k) := (le_abs_self M).trans ((le_max_right _ _).trans hge)
    have hsq_ge : r k * jac (U k) ≤ (r k * jac (U k)) ^ 2 := by nlinarith
    nlinarith
  have hDU_div_r : Tendsto (fun k => dist (central (D k)).val (central (U k)).val / r k) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k => (Double.cost + 1) / (r k * jac (U k))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hrjac).const_mul (Double.cost + 1)
    refine squeeze_zero' (hr_pos.mono fun k hk => div_nonneg dist_nonneg hk.le) ?_ hinv
    filter_upwards [hr_pos, hD] with k hk hDk
    have hjac_pos : 0 < jac (U k) := jac_pos (U k)
    rw [div_le_div_iff₀ hk (mul_pos hk hjac_pos)]
    have h1 : dist (central (D k)).val (central (U k)).val * (r k * jac (U k)) =
        (dist (central (D k)).val (central (U k)).val * jac (U k)) * r k := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hDk.2.2.le hk.le
  have hDU_div_d : Tendsto (fun k => dist (central (D k)).val (central (U k)).val /
      dist c (central (U k)).val) atTop (𝓝 0) := by
    have hquarter : Tendsto (fun k => (1 / 4 : ℝ) * (dist (central (D k)).val (central (U k)).val / r k))
        atTop (𝓝 0) := by simpa using hDU_div_r.const_mul (1 / 4 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg dist_nonneg dist_nonneg) ?_ hquarter
    filter_upwards [hr_pos, h4le] with k hk h4k
    have h1 : dist (central (D k)).val (central (U k)).val / dist c (central (U k)).val ≤
        dist (central (D k)).val (central (U k)).val / (4 * r k) :=
      div_le_div_of_nonneg_left dist_nonneg (by positivity) h4k
    have h2 : dist (central (D k)).val (central (U k)).val / (4 * r k) =
        (1 / 4 : ℝ) * (dist (central (D k)).val (central (U k)).val / r k) := by ring
    linarith
  have hratio1 : Tendsto (fun k => dist c (central (D k)).val / dist c (central (U k)).val) atTop (𝓝 1) := by
    have hlo : Tendsto (fun k => 1 - dist (central (D k)).val (central (U k)).val /
        dist c (central (U k)).val) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hDU_div_d
      rwa [sub_zero] at h
    have hhi : Tendsto (fun k => 1 + dist (central (D k)).val (central (U k)).val /
        dist c (central (U k)).val) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hDU_div_d
      rwa [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hr_pos, h4le] with k hk h4k
      have hd_pos : 0 < dist c (central (U k)).val := by linarith
      have htri := dist_triangle c (central (D k)).val (central (U k)).val
      rw [sub_le_iff_le_add, ← add_div, one_le_div hd_pos]
      linarith
    · filter_upwards [hr_pos, h4le] with k hk h4k
      have hd_pos : 0 < dist c (central (U k)).val := by linarith
      have htri := dist_triangle c (central (U k)).val (central (D k)).val
      rw [dist_comm (central (U k)).val (central (D k)).val] at htri
      rw [← div_self hd_pos.ne', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
  have hunw := Perturbation.unweighted hwin hrjac
  have hloc : Tendsto (fun k => Perturbation.localTotal (U k)) atTop
      (𝓝 (-2 * (volume.real attracting : ℂ))) := by
    have h : Tendsto (fun k => Perturbation.localTotal (U k)) atTop (𝓝 Shape.radialTotal) := hunw.2
    rwa [Shape.radial_eq] at h
  obtain ⟨U', D', hdist0, _, hsum_inv0⟩ :=
    microscopicWindowPeer_paired_koebe_density_bound hrb hpeer hzd
  refine ⟨⟨U, D, r, hwin, h4le, hrjac, hscore_lb, hscore_atTop, hratio1, hloc⟩,
    ⟨U', D', hdist0, hsum_inv0⟩, ?_⟩
  by_cases hA : ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖
  · left
    rcases hA with ⟨η, hη, hlower⟩
    obtain ⟨C₀, hC₀, hpig⟩ := infiniteReturns_halfA_late_annular_pigeonhole
    refine ⟨η, hη, hlower, C₀, hC₀, fun N {δ} hδ => ?_⟩
    obtain ⟨ρ, hρ, hρδ, J, hcard, i, hiJ, hN, hel, hlo, hhi, hdi_lb, hd1_lt⟩ :=
      hpig hinf hη hlower N hδ
    have hdi_lt : ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) := by
      have hsucc : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
        rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
      have hdi_pos : 0 < ‖dyn c i‖ := lt_of_lt_of_le (by positivity) hdi_lb
      have h1 : ρ * ‖dyn c i‖ < ‖dyn c (i + 1)‖ := by
        rw [hsucc]
        have : 2 * (ρ / 2) * ‖dyn c i‖ < 2 * ‖critical i c‖ * ‖dyn c i‖ := by nlinarith
        linarith
      have h2 : ρ * ‖dyn c i‖ < (J.card : ℝ) / C₀ := lt_trans h1 hd1_lt
      have h3 : (C₀ * ρ) * ‖dyn c i‖ < (J.card : ℝ) := by
        have := (lt_div_iff₀ hC₀).mp h2
        linarith
      exact (lt_div_iff₀' (mul_pos hC₀ hρ)).mpr h3
    exact ⟨ρ, hρ, hρδ, J, hcard, i, hiJ, hN, hel, hlo, hhi, hdi_lb, hdi_lt, hd1_lt⟩
  · right
    have hB : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
      intro η hη
      by_contra hall
      push Not at hall
      exact hA ⟨η, hη, hall⟩
    exact ⟨hB, fun {C B t} hC hBpos ht =>
      low_barrier_total_log_growth_of_inf_dyn_zero_of_not_ample hinf hna hB hC ht hBpos⟩

/-- **Original Theorem 5 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):** -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_dyn_prefix_pigeonhole_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
          Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
          (∀ᶠ k in atTop, 16 * (r k * jac (U k)) ^ 2 ≤ score c (U k)) ∧
          Tendsto (fun k => score c (U k)) atTop atTop) ∧
        ((∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        (∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
          ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
            let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
            (∀ n, 1 ≤ m n) ∧
            (∀ n (i : Fin (m n)),
              r n / 4 < dist c (central (V n i.castSucc)).val ∧
              dist c (central (V n i.castSucc)).val < 3 * r n ∧
              1 / (12 * r n) ≤ jac (V n i.castSucc)) ∧
            (∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc)))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_hidden_annular_shell_cells]
  have hcell2_eq :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        (∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
          Tendsto (fun k => r k * jac (U k)) atTop atTop ∧
          (∀ᶠ k in atTop, 16 * (r k * jac (U k)) ^ 2 ≤ score c (U k)) ∧
          Tendsto (fun k => score c (U k)) atTop atTop) ∧
        ((∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} := by
    ext c
    constructor
    · rintro ⟨hinf, hrb, hpeer, hmic, hzd, hna⟩
      obtain ⟨⟨U, _D, r, _, _, hrjac, hsc_lb, hsc_top, _, _⟩, _, hsplit⟩ :=
        microscopicWindowPeer_score_blowup_and_half_split_lock hinf hrb hpeer hmic hzd hna
      refine ⟨hinf, hrb, hpeer, hmic, hzd, hna, ⟨U, r, hrjac, hsc_lb, hsc_top⟩, ?_⟩
      rcases hsplit with ⟨η, hη, hlow, _⟩ | hB
      · exact Or.inl ⟨η, hη, hlow⟩
      · exact Or.inr hB
    · rintro ⟨hinf, hrb, hpeer, hmic, hzd, hna, _, _⟩
      exact ⟨hinf, hrb, hpeer, hmic, hzd, hna⟩
  have hhidden_lock : ∀ {c : ℂ}, Renorm.InfiniteReturns c → c ∈ Periods.hidden →
      ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
            ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
              C₀ * η < (J.card : ℝ) ∧
              (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
              (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
          ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B)) := by
    intro c hinf hh
    by_cases hA : ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖
    · left
      rcases hA with ⟨η, hη, hlower⟩
      obtain ⟨C₀, hC₀, hsan⟩ := hidden_halfA_annular_pigeonhole_cubic_pinch_sandwich
      refine ⟨η, hη, hlower, C₀, hC₀, fun N {δ} hδ => ?_⟩
      obtain ⟨ρ, hρ, hρle, J, hcard, hall, i, hiJ, _, hd1, _, hdi, hS⟩ :=
        hsan hh hinf hη hlower N hδ
      exact ⟨ρ, hρ, hρle, J, hcard, fun k hk => ⟨(hall k hk).1, (hall k hk).2.2.2.2.2.1⟩, ⟨i, hiJ, hd1, hdi, hS⟩⟩
    · right
      have hB : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
        intro η hη
        by_contra hall
        push Not at hall
        exact hA ⟨η, hη, hall⟩
      exact ⟨hB, (hidden_halfB_superlog_barrier_and_pinch_dichotomy hh hinf hB).1⟩
  have hcell4_eq :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        hhidden_lock hinf hh⟩
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _⟩
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  have hcell5_eq :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B)} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Tendsto (Contacts.gain c) atTop (𝓝 0) ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i) ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          ∀ r ∈ Ioo (0 : ℝ) (Metric.infDist c Mᶜ),
            ∃ w ∈ sphere c r, w ∈ Sublevel.piece c n B ∧ ‖dyn w n‖ < B) ∧
        Subexponential c ∧
        (∀ n : ℕ, ‖deriv (critical n) c‖ ≤ 2 / Metric.infDist c Mᶜ) ∧
        (∀ s : ℂ, HasSum (fun j => (dyn c j)⁻¹) s → s = 0) ∧
        (∀ q : ℕ,
          ‖deriv (critical q) c‖ ^ 2 ≤
            (128 / (Metric.infDist c Mᶜ) ^ 2) * ‖critical q c‖) ∧
        (∀ q : ℕ, ‖critical q c‖ ≤ Metric.infDist c Mᶜ / 8 →
          1 / 2 ≤ ‖deriv (critical (q + 1)) c‖ ∧
          1 / 2 ≤ ‖dyn c (q + 1)‖ * ‖∑ j ∈ Finset.range (q + 2), (dyn c j)⁻¹‖) ∧
        ¬ Summable (fun n : ℕ => ‖(dyn c n)⁻¹‖) ∧
        ¬ Expanding c ∧
        ¬ Nonrecurrent c ∧
        (∀ {n : ℕ} {B : ℝ}, 0 < n → ‖dyn c n‖ < B →
          Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c n‖) ≤
            2 * Surgery.Barrier.total c n B) ∧
        ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
          ∀ {C B M : ℝ}, 1 ≤ C → 0 < B →
            ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
              M < Surgery.Barrier.total c (n + 1) B) ∧
        ((∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
              ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
                C₀ * η < (J.card : ℝ) ∧
                (∀ i ∈ J, N ≤ i ∧ ‖deriv (critical (i + 1)) c - 1‖ ^ 2 ≤
                  (512 / (Metric.infDist c Mᶜ) ^ 2) * ρ ^ 3) ∧
                (∃ i ∈ J, ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ ∧
                  ‖dyn c i‖ < (J.card : ℝ) / (C₀ * ρ) ∧
                  C₀ / (2 * (J.card : ℝ)) < ‖∑ t ∈ Finset.range (i + 2), (dyn c t)⁻¹‖)) ∨
          ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
            ∀ {C B t : ℝ}, 1 ≤ C → 0 < B → 0 < t →
              ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
                t * Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B))} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        hhidden_lock hinf hh⟩
    · rintro ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _⟩
      exact ⟨hinf, hh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  rw [hcell2_eq, hcell4_eq, hcell5_eq]

end
