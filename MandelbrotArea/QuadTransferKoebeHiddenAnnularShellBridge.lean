module

public import MandelbrotArea.QuadTransferKoebeHiddenNonSummableBarrierBridge
public import MandelbrotArea.QuadTransferHiddenMultiplicativeHarnackBridge
public import MandelbrotArea.QuadTransferAnnularBarrierLogBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 143: All-Iterate `C¹` Sub-Disk Return Convergence, Half-A `O(ρ^(3/2))` Annular Signed-Prefix Collapse & Half-B Barrier-Total Divergence on `Periods.hidden`, and Cell 3 Uniform Shell Jacobian & Score Blowup

Building directly on Pass 142 (`QuadTransferKoebeHiddenNonSummableBarrierBridge.lean`):

1. **Original Theorem 1 (`hidden_return_subdisk_all_iterate_deriv_collapse`):**
   Upgrades Pass 124's `hidden_deep_return_uniform_subdisk_collapse` to full `C¹` convergence
   for EVERY post-return iterate `j : ℕ`: along any return sequence `critical (n k) c → 0`
   at `c ∈ Periods.hidden`, on every compact sub-disk `closedBall c r` (`0 < r < R₀`),
   `deriv (critical (n k + 1 + j)) → deriv (critical j)` uniformly on `closedBall c r`.

2. **Original Theorem 2 (`hidden_halfA_annular_signed_prefix_cubic_squeeze`):**
   Fuses `QuadTransferAnnularBarrierLogBridge.infiniteReturns_halfA_late_annular_eligible_card`
   with Pass 141's quadratic derivative squeeze & next-step transversality lock on Half-A
   `Periods.hidden ∩ InfiniteReturns`: produces universal `C₀ > 0` such that for every
   `N : ℕ` and `δ > 0`, there exist `ρ ∈ (0, min δ (R₀ / 8)]` and `J : Finset ℕ` with
   `C₀ * η < J.card` where every `i ∈ J` satisfies `N ≤ i`, `Eligible c i`,
   `ρ / 2 < ‖critical i c‖ ≤ ρ`, `η / (2 * ρ) ≤ ‖dyn c i‖`,
   `‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ^ 2 ≤ (512 / (R₀ * η) ^ 2) * ρ ^ 3`,
   `1 / 2 ≤ ‖deriv (critical (i + 1)) c‖`, and
   `1 / 2 ≤ ‖dyn c (i + 1)‖ * ‖∑ j ∈ Finset.range (i + 2), (dyn c j)⁻¹‖`.

3. **Original Theorem 3 (`hidden_halfB_barrier_total_divergence_and_log_sandwich`):**
   Fuses Pass 142's global logarithmic `Surgery.Barrier.total` floor on `Periods.hidden` with
   `QuadTransferAnnularBarrierLogBridge.infiniteReturns_log_drop_poly_upper` and
   `low_dyn_tendsto_zero_of_inf_dyn_zero`: proves the simultaneous `Optimal.returns` /
   `Surgery.Barrier.total` logarithmic sandwich and unconditional divergence
   `Low c C (n + 1) → M < Surgery.Barrier.total c (n + 1) B` along Half B.

4. **Original Theorem 4 (`multiScaleShellCrowd_uniform_shell_jacobian_and_score_blowup`):**
   On Cell 3 (`MultiScaleShellCrowd c`), proves that on every geometric shell `r n = r₀ * 16⁻ⁿ`,
   every component `V n i.castSucc` satisfies `r n / 4 < dist c (central (V n i.castSucc)).val < 3 * r n`,
   geometric Jacobian blowup `1 / (12 * r n) ≤ jac (V n i.castSucc)`, and uniform conformal-score
   blowup `∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc)`.

5. **Original Theorem 5 (`volume_infiniteReturns_eq_zero_iff_fivefold_hidden_annular_shell_cells`):**
   Upgrades Pass 142's exact 5-cell equivalence for `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
   by equipping Cells 4 & 5 with the Half-A/Half-B `O(ρ^(3/2))` signed-prefix vs
   `Surgery.Barrier.total` divergence lock and Cell 3 with uniform shell Jacobian & score blowup.
-/

namespace MandelbrotArea.QuadTransferKoebeHiddenAnnularShellBridge

noncomputable section

open scoped Topology Real ENNReal Classical
open MeasureTheory Filter Set Metric
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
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
open MandelbrotArea.QuadTransferKoebeHiddenCauchyPrefixBridge
open MandelbrotArea.QuadTransferKoebeHiddenSqueezeWeightBridge
open MandelbrotArea.QuadTransferKoebeHiddenNonSummableBarrierBridge

/-- Original Theorem 1 (Cells 4 & 5 — Uniform `C¹` Post-Return Convergence on Every Compact
Sub-Disk `closedBall c r ⊂ ball c R₀` for Every Post-Return Iterate `j : ℕ`):
Extends Pass 124's `hidden_deep_return_uniform_subdisk_collapse` to `deriv (critical (n k + 1 + j)) →
deriv (critical j)` uniformly on `closedBall c r` by induction on `j` using `param_succ` and
Pass 140's uniform Cauchy bound `‖deriv (critical m) w‖ ≤ 2 / (R₀ - r)`. -/
public theorem hidden_return_subdisk_all_iterate_deriv_collapse
    {c : ℂ} (hh : c ∈ Periods.hidden) {n : ℕ → ℕ}
    (hcrit_zero : Tendsto (fun k => critical (n k) c) atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Metric.infDist c Mᶜ) :
    ∀ j : ℕ, ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖critical (n k + 1 + j) w - critical j w‖ < ε ∧
      ‖deriv (critical (n k + 1 + j)) w - deriv (critical j) w‖ < ε := by
  set R₀ := Metric.infDist c Mᶜ
  have hsub := hidden_deep_return_uniform_subdisk_collapse hh hcrit_zero hr0 hr
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hRgap : 0 < R₀ - r := by linarith
  have hinf_ge : ∀ w ∈ closedBall c r, R₀ - r ≤ Metric.infDist w Mᶜ := by
    intro w hw
    have hwc : dist w c ≤ r := Metric.mem_closedBall.mp hw
    have htri : Metric.infDist c Mᶜ ≤ Metric.infDist w Mᶜ + dist c w :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm] at htri
    linarith
  have hderiv_unif_bd : ∀ (m : ℕ) (w : ℂ), w ∈ closedBall c r →
      ‖deriv (critical m) w‖ ≤ 2 / (R₀ - r) := by
    intro m w hw
    have hw_ball : w ∈ ball c R₀ := closedBall_subset_ball hr hw
    have hw_hid : w ∈ Periods.hidden := hmax.2.1 hw_ball
    have hbd := (hidden_uniform_cauchy_all_orders_and_subexponential hw_hid).2.1 m
    have hge := hinf_ge w hw
    exact hbd.trans (div_le_div_of_nonneg_left (by norm_num) hRgap hge)
  have hcrit_unif_bd : ∀ (m : ℕ) (w : ℂ), w ∈ closedBall c r →
      ‖critical m w‖ ≤ 2 := fun m w hw =>
    (hmax.2.2.1 w (closedBall_subset_ball hr hw) m).2
  intro j
  induction j with
  | zero =>
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := hsub.2.2.2 0 ε hε
    obtain ⟨K₂, hK₂⟩ := hsub.2.2.1 ε hε
    refine ⟨max K₁ K₂, fun k hk w hw => ?_⟩
    have h1 := hK₁ k (le_trans (le_max_left _ _) hk) w hw
    have h2 := hK₂ k (le_trans (le_max_right _ _) hk) w hw
    have hd0 : deriv (critical 0) w = 1 := by
      have heq : critical 0 = id := by ext z; simp [critical]
      rw [heq, deriv_id]
    simpa [hd0] using And.intro h1 h2
  | succ j ih =>
    intro ε hε
    have hM_pos : 0 < 4 / (R₀ - r) := by positivity
    set δ : ℝ := min (ε / 4) (min (ε / 8) (ε / (8 / (R₀ - r))))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨K, hK⟩ := ih δ hδ_pos
    refine ⟨K, fun k hk w hw => ?_⟩
    obtain ⟨hcj, hdj⟩ := hK k hk w hw
    have hnext_c : critical (n k + 1 + (j + 1)) w - critical (j + 1) w =
        (critical (n k + 1 + j) w - critical j w) *
        (critical (n k + 1 + j) w + critical j w) := by
      have h1 : critical (n k + 1 + (j + 1)) w = (critical (n k + 1 + j) w) ^ 2 + w := rfl
      have h2 : critical (j + 1) w = (critical j w) ^ 2 + w := rfl
      rw [h1, h2]
      ring
    have hnext_c_lt : ‖critical (n k + 1 + (j + 1)) w - critical (j + 1) w‖ < ε := by
      rw [hnext_c, norm_mul]
      have hsum_le : ‖critical (n k + 1 + j) w + critical j w‖ ≤ 4 := by
        calc ‖critical (n k + 1 + j) w + critical j w‖
            ≤ ‖critical (n k + 1 + j) w‖ + ‖critical j w‖ := norm_add_le _ _
          _ ≤ 2 + 2 := add_le_add (hcrit_unif_bd _ w hw) (hcrit_unif_bd _ w hw)
          _ = 4 := by norm_num
      have hδ1 : δ ≤ ε / 4 := min_le_left _ _
      calc ‖critical (n k + 1 + j) w - critical j w‖ *
            ‖critical (n k + 1 + j) w + critical j w‖
          ≤ ‖critical (n k + 1 + j) w - critical j w‖ * 4 :=
            mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
        _ < δ * 4 := by linarith
        _ ≤ (ε / 4) * 4 := by linarith
        _ = ε := by ring
    have hnext_d : deriv (critical (n k + 1 + (j + 1))) w - deriv (critical (j + 1)) w =
        2 * (critical (n k + 1 + j) w - critical j w) * deriv (critical (n k + 1 + j)) w +
        2 * critical j w * (deriv (critical (n k + 1 + j)) w - deriv (critical j) w) := by
      have h1 := param_succ w (n k + 1 + j)
      have h2 := param_succ w j
      rw [show n k + 1 + (j + 1) = n k + 1 + j + 1 by omega, h1, h2]
      ring
    have hnext_d_lt : ‖deriv (critical (n k + 1 + (j + 1))) w - deriv (critical (j + 1)) w‖ < ε := by
      rw [hnext_d]
      have htri := norm_add_le
        (2 * (critical (n k + 1 + j) w - critical j w) * deriv (critical (n k + 1 + j)) w)
        (2 * critical j w * (deriv (critical (n k + 1 + j)) w - deriv (critical j) w))
      have ht1 : ‖2 * (critical (n k + 1 + j) w - critical j w) * deriv (critical (n k + 1 + j)) w‖ <
          ε / 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have hd_bd : ‖deriv (critical (n k + 1 + j)) w‖ ≤ 2 / (R₀ - r) :=
          hderiv_unif_bd _ w hw
        have hδ3 : δ ≤ ε / (8 / (R₀ - r)) := (min_le_right _ _).trans (min_le_right _ _)
        have hmul1 : 2 * ‖critical (n k + 1 + j) w - critical j w‖ *
            ‖deriv (critical (n k + 1 + j)) w‖ ≤
            2 * ‖critical (n k + 1 + j) w - critical j w‖ * (2 / (R₀ - r)) := by
          gcongr
        have hmul2 : 2 * ‖critical (n k + 1 + j) w - critical j w‖ * (2 / (R₀ - r)) <
            2 * δ * (2 / (R₀ - r)) := by
          have : 0 < 2 / (R₀ - r) := by positivity
          nlinarith
        have hmul3 : 2 * δ * (2 / (R₀ - r)) ≤ ε / 2 := by
          have hEq : 2 * (ε / (8 / (R₀ - r))) * (2 / (R₀ - r)) = ε / 2 := by
            field_simp [hRgap.ne']
            ring
          have hle : 2 * δ * (2 / (R₀ - r)) ≤ 2 * (ε / (8 / (R₀ - r))) * (2 / (R₀ - r)) := by
            gcongr
          linarith
        linarith
      have ht2 : ‖2 * critical j w * (deriv (critical (n k + 1 + j)) w - deriv (critical j) w)‖ <
          ε / 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have hc_bd : ‖critical j w‖ ≤ 2 := hcrit_unif_bd j w hw
        have hδ2 : δ ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
        calc (2 : ℝ) * ‖critical j w‖ *
              ‖deriv (critical (n k + 1 + j)) w - deriv (critical j) w‖
            ≤ 2 * 2 * ‖deriv (critical (n k + 1 + j)) w - deriv (critical j) w‖ := by
              gcongr
          _ < 4 * δ := by linarith
          _ ≤ 4 * (ε / 8) := by linarith
          _ = ε / 2 := by ring
      linarith
    exact ⟨hnext_c_lt, hnext_d_lt⟩

/-- Original Theorem 2 (Cells 4 & 5 — Half-A Annular `O(ρ^(3/2))` Signed-Prefix Collapse &
Next-Step Transversality Lock on `Periods.hidden ∩ InfiniteReturns`):
Combines `infiniteReturns_halfA_late_annular_eligible_card` with Pass 141's quadratic
derivative squeeze and next-step transversality floor. -/
public theorem hidden_halfA_annular_signed_prefix_cubic_squeeze :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {c : ℂ} {η : ℝ},
      c ∈ Periods.hidden → Renorm.InfiniteReturns c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
      ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min δ (Metric.infDist c Mᶜ / 8) ∧ ∃ J : Finset ℕ,
          C₀ * η < (J.card : ℝ) ∧
          ∀ i ∈ J, N ≤ i ∧ Eligible c i ∧ ρ / 2 < ‖critical i c‖ ∧
            ‖critical i c‖ ≤ ρ ∧ η / (2 * ρ) ≤ ‖dyn c i‖ ∧
            ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ^ 2 ≤
              (512 / (Metric.infDist c Mᶜ * η) ^ 2) * ρ ^ 3 ∧
            1 / 2 ≤ ‖deriv (critical (i + 1)) c‖ ∧
            1 / 2 ≤ ‖dyn c (i + 1)‖ * ‖∑ j ∈ Finset.range (i + 2), (dyn c j)⁻¹‖ := by
  obtain ⟨C₀, hC₀, hann⟩ := infiniteReturns_halfA_late_annular_eligible_card
  refine ⟨C₀, hC₀, fun {c η} hh hinf hη hlower N {δ} hδ => ?_⟩
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  set R₀ := Metric.infDist c Mᶜ
  have hδ' : 0 < min δ (R₀ / 8) := lt_min hδ (by positivity)
  obtain ⟨ρ, hρ, hρle, J, hcard, hJ⟩ := hann hinf hη hlower N hδ'
  have hsq := hidden_zero_free_deriv_squeeze_and_succ_transversality hh
  refine ⟨ρ, hρ, hρle, J, hcard, fun i hi => ?_⟩
  obtain ⟨hN, hel, hlo, hhi, hdyn⟩ := hJ i hi
  have hcrit_small : ‖critical i c‖ ≤ R₀ / 8 := hhi.trans (hρle.trans (min_le_right _ _))
  have hsucc := hsq.2.2.1 i hcrit_small
  have hpref_sq := hsq.2.1 i
  have hdyn_sq : (η / (2 * ρ)) ^ 2 ≤ ‖dyn c i‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdyn 2
  have hsum_sq :
      ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ^ 2 ≤ (512 / (R₀ * η) ^ 2) * ρ ^ 3 := by
    have h1 : (η / (2 * ρ)) ^ 2 * ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ^ 2 ≤
        (128 / R₀ ^ 2) * ρ := by
      calc (η / (2 * ρ)) ^ 2 * ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ^ 2
          ≤ ‖dyn c i‖ ^ 2 * ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hdyn_sq (sq_nonneg _)
        _ ≤ (128 / R₀ ^ 2) * ‖critical i c‖ := hpref_sq
        _ ≤ (128 / R₀ ^ 2) * ρ := mul_le_mul_of_nonneg_left hhi (by positivity)
    have hpos : 0 < (η / (2 * ρ)) ^ 2 := by positivity
    have hdiv := (le_div_iff₀' hpos).mpr h1
    have hEq : (128 / R₀ ^ 2) * ρ / (η / (2 * ρ)) ^ 2 = (512 / (R₀ * η) ^ 2) * ρ ^ 3 := by
      field_simp [hR₀.ne', hη.ne', hρ.ne']
      ring
    linarith
  exact ⟨hN, hel, hlo, hhi, hdyn, hsum_sq, hsucc.1, hsucc.2⟩

/-- Original Theorem 3 (Cells 4 & 5 — Half-B `Surgery.Barrier.total` Unconditional Divergence &
`Optimal.returns` Logarithmic Sandwich on `Periods.hidden ∩ InfiniteReturns`):
Combines Pass 142's `hidden_global_barrier_total_log_lower_bound` with
`infiniteReturns_log_drop_poly_upper` and `low_dyn_tendsto_zero_of_inf_dyn_zero`. -/
public theorem hidden_halfB_barrier_total_divergence_and_log_sandwich
    {c : ℂ} (hh : c ∈ Periods.hidden) (hinf : Renorm.InfiniteReturns c) :
    (∀ {B : ℝ}, 0 < B → ∀ n : ℕ, ‖dyn c (n + 1)‖ < B →
      Real.sqrt (Metric.infDist c Mᶜ / 8) * Real.log (B / ‖dyn c (n + 1)‖) ≤
        2 * Surgery.Barrier.total c (n + 1) B ∧
      Real.log (B / ‖dyn c (n + 1)‖) ≤
        Real.log B + Optimal.exponent * Real.log ((n : ℝ) + 2)) ∧
    ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) →
      ∀ {C B L : ℝ}, 1 ≤ C → 0 < B →
        ∀ᶠ n : ℕ in atTop, Visits.Low c C (n + 1) →
          L < Surgery.Barrier.total c (n + 1) B) := by
  have hmax := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hR₀ : 0 < Metric.infDist c Mᶜ := hmax.1
  refine ⟨fun {B} hB n hlt => ?_, fun hinf0 {C B L} hC hB => ?_⟩
  · exact ⟨(hidden_global_barrier_total_log_lower_bound hh (Nat.succ_pos n) hlt).2,
      infiniteReturns_log_drop_poly_upper hinf hB n⟩
  · set α : ℝ := Real.sqrt (Metric.infDist c Mᶜ / 8)
    have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
    let K : ℝ := max 1 ((2 * L + 2) / α)
    let ε : ℝ := min B (B * Real.exp (-K))
    have hε : 0 < ε := lt_min hB (mul_pos hB (Real.exp_pos _))
    filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC hε hinf0] with n hdyn hlow
    have hltε : ‖dyn c (n + 1)‖ < ε := hdyn hlow
    have hltB : ‖dyn c (n + 1)‖ < B := lt_of_lt_of_le hltε (min_le_left _ _)
    have hltE : ‖dyn c (n + 1)‖ < B * Real.exp (-K) := lt_of_lt_of_le hltε (min_le_right _ _)
    have hdn_pos : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr (hinf.nonzero (n + 1))
    have hratio : Real.exp K < B / ‖dyn c (n + 1)‖ := by
      rw [lt_div_iff₀ hdn_pos]
      have hmul := mul_lt_mul_of_pos_right hltE (Real.exp_pos K)
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      linarith
    have hlogK : K < Real.log (B / ‖dyn c (n + 1)‖) := by
      have h1 := Real.log_lt_log (Real.exp_pos K) hratio
      rwa [Real.log_exp] at h1
    have hbar := (hidden_global_barrier_total_log_lower_bound hh (Nat.succ_pos n) hltB).2
    have hK_ge : (2 * L + 2) / α ≤ K := le_max_right _ _
    have hαK : 2 * L + 2 ≤ α * K := by
      have := (div_le_iff₀ hα).mp hK_ge
      linarith
    have hαlog : α * K < α * Real.log (B / ‖dyn c (n + 1)‖) :=
      mul_lt_mul_of_pos_left hlogK hα
    linarith

/-- Original Theorem 4 (Cell 3 — Uniform Geometric Shell Jacobian & Conformal-Score Blowup on
`MultiScaleShellCrowd c`):
Every component `V n i.castSucc` in geometric shell `r n = r₀ * 16⁻ⁿ` lies in the annulus
`r n / 4 < dist c (central (V n i.castSucc)).val < 3 * r n`, has geometric Jacobian lower bound
`1 / (12 * r n) ≤ jac (V n i.castSucc)`, and satisfies uniform conformal-score blowup
`∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc)`. -/
public theorem multiScaleShellCrowd_uniform_shell_jacobian_and_score_blowup
    {c : ℂ} (hcrowd : MultiScaleShellCrowd c) :
    ∃ (C₀ r₀ : ℝ), 1 ≤ C₀ ∧ 0 < r₀ ∧
      ∃ (m : ℕ → ℕ) (V : ∀ n : ℕ, Fin (m n + 1) → ↑components),
        let r : ℕ → ℝ := fun n => r₀ * ((16 : ℝ)⁻¹) ^ n
        (∀ n, 1 ≤ m n) ∧
        (∀ n (i : Fin (m n)),
          r n / 4 < dist c (central (V n i.castSucc)).val ∧
          dist c (central (V n i.castSucc)).val < 3 * r n ∧
          1 / (12 * r n) ≤ jac (V n i.castSucc)) ∧
        (∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc)) := by
  rcases hcrowd with ⟨C₀, r₀, hC₀, hr₀, m, V, hm, hsub, hsqrt_lb, hsum0, hm_inf⟩
  refine ⟨C₀, r₀, hC₀, hr₀, m, V, hm, ?_, ?_⟩
  · intro n i
    set rn : ℝ := r₀ * ((16 : ℝ)⁻¹) ^ n
    have hrn_pos : 0 < rn := by positivity
    set U : ↑components := V n i.castSucc
    have hjpos : 0 < jac U := jac_pos U
    have hrad_pos : 0 < 1 / (4 * jac U) := by positivity
    have hcent_mem : (central U).val ∈ ball (central U).val (1 / (4 * jac U)) :=
      mem_ball_self hrad_pos
    have hcent_ann := (hsub n i hcent_mem).2
    have hjac_lb : 1 / (12 * rn) ≤ jac U := by
      by_contra hlt
      push Not at hlt
      have hrad_gt : 3 * rn < 1 / (4 * jac U) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * jac U)]
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * rn)).mp hlt
        linarith
      let ρ : ℝ := (3 * rn + 1 / (4 * jac U)) / 2
      have hρ_gt : 3 * rn < ρ := by dsimp [ρ]; linarith
      have hρ_lt : ρ < 1 / (4 * jac U) := by dsimp [ρ]; linarith
      have hz1 : (central U).val + (ρ : ℂ) ∈ ball (central U).val (1 / (4 * jac U)) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact hρ_lt
      have hz2 : (central U).val - (ρ : ℂ) ∈ ball (central U).val (1 / (4 * jac U)) := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact hρ_lt
      have hd1 : dist c ((central U).val + (ρ : ℂ)) < 3 * rn := (hsub n i hz1).2.2
      have hd2 : dist c ((central U).val - (ρ : ℂ)) < 3 * rn := (hsub n i hz2).2.2
      have htri : dist ((central U).val + (ρ : ℂ)) ((central U).val - (ρ : ℂ)) ≤
          dist ((central U).val + (ρ : ℂ)) c + dist c ((central U).val - (ρ : ℂ)) :=
        dist_triangle _ c _
      rw [dist_comm ((central U).val + (ρ : ℂ)) c] at htri
      have h2ρ : dist ((central U).val + (ρ : ℂ)) ((central U).val - (ρ : ℂ)) = 2 * ρ := by
        rw [dist_eq_norm, show (central U).val + (ρ : ℂ) - ((central U).val - (ρ : ℂ)) =
          ((2 * ρ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      linarith
    exact ⟨hcent_ann.1, hcent_ann.2, hjac_lb⟩
  · intro S
    set T : ℝ := max 1 S
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 S)
    have hinv_pos : 0 < T⁻¹ := inv_pos.mpr hT_pos
    filter_upwards [hsum0.eventually (gt_mem_nhds hinv_pos)] with n hn i
    have hterm_le : (score c (V n i.castSucc))⁻¹ ≤
        ∑ j : Fin (m n), (score c (V n j.castSucc))⁻¹ :=
      Finset.single_le_sum (f := fun j : Fin (m n) => (score c (V n j.castSucc))⁻¹)
        (fun j _ => inv_nonneg.mpr (by unfold score; positivity)) (Finset.mem_univ i)
    have hterm_lt : (score c (V n i.castSucc))⁻¹ < T⁻¹ := hterm_le.trans_lt hn
    have hsc_pos : 0 < score c (V n i.castSucc) := by
      unfold score
      have hcent_mem : (central (V n i.castSucc)).val ∈
          ball (central (V n i.castSucc)).val (1 / (4 * jac (V n i.castSucc))) :=
        mem_ball_self (by have := jac_pos (V n i.castSucc); positivity)
      have hdist_pos : 0 < dist c (central (V n i.castSucc)).val := by
        have h1 := (hsub n i hcent_mem).2.1
        have h2 : 0 < r₀ * ((16 : ℝ)⁻¹) ^ n / 4 := by positivity
        linarith
      have hjpos : 0 < jac (V n i.castSucc) := jac_pos (V n i.castSucc)
      positivity
    have hT_lt : T < score c (V n i.castSucc) := (inv_lt_inv₀ hsc_pos hT_pos).mp hterm_lt
    exact (le_max_right 1 S).trans_lt hT_lt

/-- Original Theorem 5 (Upgraded 5-Cell Equivalence for `volume {c | InfiniteReturns c} = 0`):
Equips Cell 3 with uniform geometric shell Jacobian & score blowup, and Cells 4 & 5 on
`Periods.hidden` with the Half-B unconditional `Surgery.Barrier.total` divergence lock. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_hidden_annular_shell_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        (StrictInteriorMacroscopicWindowPeer c ∨ BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroFreeCauchyMacroWindow c ∧
        MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        (∀ i : ℕ, 1 ≤ ((i : ℝ) + 1) ^ 3 * ‖dyn c i‖ ∧ ¬Visits.DeepPoint c i)} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c} = 0 ∧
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
              M < Surgery.Barrier.total c (n + 1) B)} = 0 ∧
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
              M < Surgery.Barrier.total c (n + 1) B)} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_hidden_nonsummable_cells]
  have hcell3 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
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
            (∀ S : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (m n), S < score c (V n i.castSucc)))} := by
    ext c
    constructor
    · rintro ⟨hinf, hrb, humc, hmse, hvl2, hcrowd, hnh, hnma, hnotA⟩
      exact ⟨hinf, hrb, humc, hmse, hvl2, hcrowd, hnh, hnma, hnotA,
        multiScaleShellCrowd_uniform_shell_jacobian_and_score_blowup hcrowd⟩
    · rintro ⟨hinf, hrb, humc, hmse, hvl2, hcrowd, hnh, hnma, hnotA, _⟩
      exact ⟨hinf, hrb, humc, hmse, hvl2, hcrowd, hnh, hnma, hnotA⟩
  have hcell4 :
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
            2 * Surgery.Barrier.total c n B)} =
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
              M < Surgery.Barrier.total c (n + 1) B)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns, hne, hnn, hlog⟩
      exact ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns, hne, hnn, hlog, (hidden_halfB_barrier_total_divergence_and_log_sandwich hh hinf).2⟩
    · rintro ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns, hne, hnn, hlog, _⟩
      exact ⟨hinf, hh, hfsp, hmic, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns, hne, hnn, hlog⟩
  have hcell5 :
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
            2 * Surgery.Barrier.total c n B)} =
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
              M < Surgery.Barrier.total c (n + 1) B)} := by
    ext c
    constructor
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns, hne, hnn, hlog⟩
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns, hne, hnn, hlog, (hidden_halfB_barrier_total_divergence_and_log_sandwich hh hinf).2⟩
    · rintro ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns, hne, hnn, hlog, _⟩
      exact ⟨hinf, hh, humc, hmse, hzd, hnotA, hgain, hpoly, hcross, hsub, hder, hsum, hsq, htr,
        hns, hne, hnn, hlog⟩
  rw [hcell3, hcell4, hcell5]

end

end MandelbrotArea.QuadTransferKoebeHiddenAnnularShellBridge
