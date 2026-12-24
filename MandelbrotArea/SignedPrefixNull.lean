module

public import MandelbrotArea.DeepReturnNull
public import MandelbrotArea.TransportCoverage
public import MandelbrotArea.ReturnGapCoverage
public import MandelbrotArea.CenterPotential
public import MandelbrotArea.PowerAnnulus
public import MandelbrotArea.Density
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Signed-prefix, center-gap, and typicality zero-area criteria for InfiniteReturns

This module strengthens `DeepReturnNull` by retaining cancellation in the signed
inverse-derivative prefixes `partialSum c j = ∑ k < j, (dyn c k)⁻¹` via
`ReturnJet.Reciprocal.Translation.PrefixTest` and `TransportCoverage`, and by
combining these with derivative-free center-gap coverage (`ReturnGapCoverage`),
almost-everywhere typicality (`Density.Subexponential`, `CenterPotential.summable`),
and unconditional inverse-derivative divergence (`ComplexDivergence`, `PowerAnnulus`).

Main results:
1. `ample_of_frequently_prefix_gap` / `infiniteReturns_prefix_gap_null`:
   pure critical-orbit gap `R` with signed-prefix `cost` (strictly sharper than
   the unsigned `4096 * (weights c n)^2` bound in `DeepReturnNull`).
2. `ample_of_frequently_prefix_clearance` / `infiniteReturns_prefix_clearance_null`:
   pure `clearance c n B` with signed-prefix `cost` (`1280 * ‖critical n c‖ * cost ≤ B * ‖signedSum‖^2`,
   strictly sharper than `8192 * ‖critical n c‖ * (weights c n)^2` in `DeepReturnNull`).
3. `cost_le_mul_weights`, `infiniteReturns_linear_prefix_gap_null`,
   `infiniteReturns_linear_prefix_clearance_null`:
   when signed prefixes and individual inverse derivatives stay bounded by `M`,
   `cost` scales linearly in `weights c n` rather than quadratically, giving
   linear-weight zero-area criteria.
4. `infiniteReturns_chain_prefix_null` and `infiniteReturns_good_return_null`:
   general `Chain` and multiplier-free `GoodReturn` zero-area criteria.
5. `infiniteReturns_center_gap_null` and `infiniteReturns_center_gaps_finite_null`:
   derivative-free center-gap zero-area criteria from `ReturnGapCoverage`.
6. `nonAmple_prefix_gap_obstruction`, `nonAmple_prefix_clearance_obstruction`,
   `nonAmple_good_return_obstruction`:
   exact eventual obstructions on every non-ample `InfiniteReturns` parameter.
7. `infiniteReturns_ae_typical` and
   `infiniteReturns_null_iff_typical_synchronized_signed_obstruction`:
   exact equivalence reducing `volume {c | InfiniteReturns c} = 0` to
   `coreExceptional`, `ThickAt exceptional`, `Subexponential`, countable
   `CenterPotential` summability, `Synchronized`, `PowerAnnulus` divergence,
   `¬ GoodReturn`, signed-prefix gap/clearance obstructions, and ring-leap
   obstructions simultaneously.
-/

open Set Filter MeasureTheory Metric
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Recurrence Renorm.Contraction
open ReturnJet.Reciprocal ReturnJet.Reciprocal.Translation

/-- Nonnegativity of the signed-prefix `cost`. -/
public lemma cost_nonneg (c : ℂ) (n : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    0 ≤ cost c S (n + 1) := by
  have hlow := lower_cost c n S
  have hw : 0 ≤ weights c n :=
    Finset.sum_nonneg fun i _ ↦ weight_nonneg c i
  exact (mul_nonneg hw hS).trans hlow

/-- Linear upper bound on `cost` when every signed prefix and inverse derivative
up to `n` is controlled by `M`. -/
public lemma cost_le_mul_weights {c : ℂ} {n : ℕ} {S M : ℝ}
    (hM : ∀ j ≤ n, ‖partialSum c j‖ + 3 * Translation.weight c j + S ≤ M) :
    cost c S (n + 1) ≤ M * weights c n := by
  unfold cost weights
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (weight_nonneg c j)

/-- Pure critical-orbit gap criterion with signed-prefix `cost`: if `c` has
`InfiniteReturns` and infinitely many bounded-multiplier returns with separation
`R` satisfying `PrefixTest c n R`, then `Ample c`. -/
public theorem ample_of_frequently_prefix_gap {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hL : 0 < L)
    (hfreq : ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
      ∃ R : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
        signedSum c n ≠ 0 ∧
        640 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1) ≤
          R * ‖signedSum c n‖ ^ 2) :
    Ample c := by
  refine Translation.isolated hinf hL (hfreq.mono ?_)
  rintro n ⟨hbound, R, hR, hgap, hne, hineq⟩
  exact ⟨hbound, R, ⟨hR, hgap⟩, ⟨hne, hineq⟩⟩

/-- Zero-area criterion for critical-orbit gaps with signed-prefix `cost`. -/
public theorem infiniteReturns_prefix_gap_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ R : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
          signedSum c n ≠ 0 ∧
          640 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1) ≤
            R * ‖signedSum c n‖ ^ 2} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, ample_of_frequently_prefix_gap hinf hL hfreq⟩

/-- Pure clearance criterion with signed-prefix `cost`: strictly sharper than
`ample_of_frequently_deep_clearance` (constant `1280` vs `8192`, and signed-prefix
`cost` vs unsigned `(weights c n)^2`). -/
public theorem ample_of_frequently_prefix_clearance {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hL : 0 < L)
    (hfreq : ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
      ∃ B : ℝ, 0 < B ∧ clearance c n B ∧ signedSum c n ≠ 0 ∧
        1280 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1) ≤
          B * ‖signedSum c n‖ ^ 2) :
    Ample c := by
  refine ample_of_frequently_prefix_gap hinf hL (hfreq.mono ?_)
  rintro n ⟨hbound, B, hB, hcl, hne, hineq⟩
  have hs_pos : 0 < ‖signedSum c n‖ := norm_pos_iff.mpr hne
  have hs_sq_pos : 0 < ‖signedSum c n‖ ^ 2 := sq_pos_of_pos hs_pos
  have hs_le_w : ‖signedSum c n‖ ≤ weights c n := partialSum_le le_rfl
  have hsq_le_cost : ‖signedSum c n‖ ^ 2 ≤ cost c ‖signedSum c n‖ (n + 1) := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hs_le_w hs_pos.le).trans (lower_cost c n ‖signedSum c n‖)
  have hB_ge : 1280 * ‖critical n c‖ ≤ B := by
    apply (mul_le_mul_iff_left₀ hs_sq_pos).mp
    have h1 : 1280 * ‖critical n c‖ * ‖signedSum c n‖ ^ 2 ≤
        1280 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1) :=
      mul_le_mul_of_nonneg_left hsq_le_cost (by positivity)
    exact h1.trans hineq
  have h2 : 2 * ‖critical n c‖ ≤ B := by
    linarith [norm_nonneg (critical n c)]
  refine ⟨hbound, B / 2, half_pos hB, Pushforward.gap_clear hcl h2, hne, ?_⟩
  linarith only [hineq]

/-- Zero-area criterion for critical-orbit clearance with signed-prefix `cost`. -/
public theorem infiniteReturns_prefix_clearance_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ B : ℝ, 0 < B ∧ clearance c n B ∧ signedSum c n ≠ 0 ∧
          1280 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1) ≤
            B * ‖signedSum c n‖ ^ 2} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, ample_of_frequently_prefix_clearance hinf hL hfreq⟩

/-- Linear-in-weight critical-orbit gap zero-area criterion when signed prefixes
and inverse derivatives are bounded by `M`. -/
public theorem infiniteReturns_linear_prefix_gap_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ R M : ℝ, 0 < R ∧ (∀ i < n, R ≤ dist (critical i c) (critical n c)) ∧
          (∀ j ≤ n, ‖partialSum c j‖ + 3 * Translation.weight c j + ‖signedSum c n‖ ≤ M) ∧
          signedSum c n ≠ 0 ∧
          640 * ‖critical n c‖ * M * weights c n ≤ R * ‖signedSum c n‖ ^ 2} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_prefix_gap_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  refine ⟨hinf, L, hL, hfreq.mono ?_⟩
  rintro n ⟨hbound, R, M, hR, hgap, hM, hne, hineq⟩
  have hcost := cost_le_mul_weights hM
  have hscale : 640 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1) ≤
      640 * ‖critical n c‖ * (M * weights c n) :=
    mul_le_mul_of_nonneg_left hcost (by positivity)
  exact ⟨hbound, R, hR, hgap, hne, hscale.trans (by linarith only [hineq])⟩

/-- Linear-in-weight clearance zero-area criterion when signed prefixes and
inverse derivatives are bounded by `M`. -/
public theorem infiniteReturns_linear_prefix_clearance_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ B M : ℝ, 0 < B ∧ clearance c n B ∧
          (∀ j ≤ n, ‖partialSum c j‖ + 3 * Translation.weight c j + ‖signedSum c n‖ ≤ M) ∧
          signedSum c n ≠ 0 ∧
          1280 * ‖critical n c‖ * M * weights c n ≤ B * ‖signedSum c n‖ ^ 2} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_prefix_clearance_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  refine ⟨hinf, L, hL, hfreq.mono ?_⟩
  rintro n ⟨hbound, B, M, hB, hcl, hM, hne, hineq⟩
  have hcost := cost_le_mul_weights hM
  have hscale : 1280 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1) ≤
      1280 * ‖critical n c‖ * (M * weights c n) :=
    mul_le_mul_of_nonneg_left hcost (by positivity)
  exact ⟨hbound, B, hB, hcl, hne, hscale.trans (by linarith only [hineq])⟩

/-- Zero-area criterion for general univalent `Chain` pullbacks satisfying
`PrefixTest`. -/
public theorem infiniteReturns_chain_prefix_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧
        ∃ f R, Chain c n f ∧ ‖dyn c n‖ * ‖deriv f 0‖ = R ∧
          PrefixTest c n R} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, hL, hfreq⟩
  exact ⟨hinf, Translation.via_chains hinf hL hfreq⟩

/-- Multiplier-free zero-area criterion for `GoodReturn` (quadratic-like
`Charts` satisfying `PrefixTest`). -/
public theorem infiniteReturns_good_return_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ᶠ n in atTop, GoodReturn c n} = 0 :=
  measure_mono_null (fun _ h ↦ h.2) Translation.null

/-- Derivative-free center-gap zero-area criterion for `InfiniteReturns`. -/
public theorem infiniteReturns_center_gap_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L B : ℝ, 0 < L ∧
      ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧ ∃ j < period H - 1,
        returnSize H j ≤ B ∧ ∃ R, 0 < R ∧ dist c (central H).val ≤ L * R ∧
          Schottky.clear (central H).val R (period H - 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, B, hL, hfreq⟩
  exact ⟨hinf, gap_coverage hL hfreq⟩

/-- Derivative-free finite-cluster center-gap zero-area criterion for
`InfiniteReturns`. -/
public theorem infiniteReturns_center_gaps_finite_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ L B : ℝ, 0 < L ∧
      ∀ᶠ n : ℕ in atTop, ∃ I : Finset ↑components, I.card = n ∧
        ∀ H ∈ I, ∃ j < period H - 1, returnSize H j ≤ B ∧
          ∃ R, 0 < R ∧ dist c (central H).val ^ 2 ≤ L * n * R ^ 2 ∧
            Schottky.clear (central H).val R (period H - 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, L, B, hL, hev⟩
  exact ⟨hinf, gaps_finite hL hev⟩

/-- Every non-ample `InfiniteReturns` parameter eventually violates the
signed-prefix gap inequality at every bounded-multiplier return. -/
public theorem nonAmple_prefix_gap_obstruction {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hna : ¬ Ample c) (hL : 0 < L) :
    ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L →
      ∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
        R * ‖signedSum c n‖ ^ 2 ≤
          640 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1) := by
  have hnot := not_frequently.mp fun h ↦ hna (ample_of_frequently_prefix_gap hinf hL h)
  filter_upwards [hnot] with n hn hbound R hR hgap
  by_cases hne : signedSum c n = 0
  · rw [hne, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (by positivity) (cost_nonneg c n le_rfl)
  · exact le_of_not_gt fun hlt ↦ hn ⟨hbound, R, hR, hgap, hne, hlt.le⟩

/-- Every non-ample `InfiniteReturns` parameter eventually violates the
signed-prefix clearance inequality at every bounded-multiplier return. -/
public theorem nonAmple_prefix_clearance_obstruction {c : ℂ} {L : ℝ}
    (hinf : InfiniteReturns c) (hna : ¬ Ample c) (hL : 0 < L) :
    ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L →
      ∀ B : ℝ, 0 < B → clearance c n B →
        B * ‖signedSum c n‖ ^ 2 ≤
          1280 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1) := by
  have hnot := not_frequently.mp fun h ↦ hna (ample_of_frequently_prefix_clearance hinf hL h)
  filter_upwards [hnot] with n hn hbound B hB hcl
  by_cases hne : signedSum c n = 0
  · rw [hne, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (by positivity) (cost_nonneg c n le_rfl)
  · exact le_of_not_gt fun hlt ↦ hn ⟨hbound, B, hB, hcl, hne, hlt.le⟩

/-- Every non-ample parameter eventually has no `GoodReturn` at all. -/
public theorem nonAmple_good_return_obstruction {c : ℂ} (hna : ¬ Ample c) :
    ∀ᶠ n in atTop, ¬ GoodReturn c n :=
  not_frequently.mp fun h ↦ hna (Translation.levels h).2.2

/-- Almost every `InfiniteReturns` parameter is thick in `exceptional`,
has subexponential parameter-derivative growth of all orders, and has
summable `CenterPotential` kernels for all exponents `2 + 1 / (m + 1)`. -/
public theorem infiniteReturns_ae_typical :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c →
      ThickAt exceptional c ∧ Subexponential c ∧
      ∀ m : ℕ, Summable (fun U : ↑components ↦
        (1 + CenterPotential.reach c U) ^ (-((2 : ℝ) + ((m : ℝ) + 1)⁻¹))) := by
  have hthick : ∀ᵐ c : ℂ ∂volume, c ∈ exceptional → ThickAt exceptional c := by
    have h := thick_ae exceptional
    rwa [ae_restrict_iff' exceptional_measurable] at h
  have hpot : ∀ᵐ c : ℂ ∂volume, ∀ m : ℕ,
      Summable (fun U : ↑components ↦
        (1 + CenterPotential.reach c U) ^ (-((2 : ℝ) + ((m : ℝ) + 1)⁻¹))) :=
    ae_all_iff.mpr fun m ↦ CenterPotential.summable
      (by linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity])
  filter_upwards [hthick, hpot] with c hth hp hinf
  have hex : c ∈ exceptional := hinf.exceptional_mem
  have ht : ThickAt exceptional c := hth hex
  exact ⟨ht, slow_of_thick sdiff_subset hex ht, hp⟩

/-- Exact reduction of `volume {c | InfiniteReturns c} = 0` to typical,
core-exceptional, synchronized parameters simultaneously satisfying
`PowerAnnulus` divergence, `¬ GoodReturn`, signed-prefix gap and clearance
obstructions, and ring-leap obstructions. -/
public theorem infiniteReturns_null_iff_typical_synchronized_signed_obstruction :
    ∃ A : ℝ, 0 < A ∧
      (volume {c : ℂ | InfiniteReturns c} = 0 ↔
        volume {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional ∧
          ThickAt exceptional c ∧ Subexponential c ∧
          (∀ m : ℕ, Summable (fun U : ↑components ↦
            (1 + CenterPotential.reach c U) ^ (-((2 : ℝ) + ((m : ℝ) + 1)⁻¹)))) ∧
          Ramified.Landing.Synchronized c A ∧
          (¬ Summable (fun i ↦ ‖(dyn c i)⁻¹‖)) ∧
          (∃ β : ℝ, 2 < β ∧ ¬ Summable (fun i ↦ ‖(dyn c i)⁻¹‖ ^ β)) ∧
          (∀ᶠ n in atTop, ¬ GoodReturn c n) ∧
          (∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L →
            ∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
              R * ‖signedSum c n‖ ^ 2 ≤
                640 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1)) ∧
          (∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L →
            ∀ B : ℝ, 0 < B → clearance c n B →
              B * ‖signedSum c n‖ ^ 2 ≤
                1280 * ‖critical n c‖ * cost c ‖signedSum c n‖ (n + 1)) ∧
          (∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L →
            ∀ B : ℝ, 0 < B → clearance c n B →
              B ^ 5 < 2 ^ 74 * (Pushforward.Rings.depth (n + 1) : ℝ) ^ 8 *
                ((n : ℝ) + 1) ^ 12 * ‖critical n c‖)} = 0) := by
  obtain ⟨A, hA, hiff⟩ := infiniteReturns_null_iff_core_synchronized
  obtain ⟨β, hβ, hpow⟩ := power_divergence
  refine ⟨A, hA, ?_⟩
  rw [hiff]
  constructor
  · intro h0
    refine measure_mono_null ?_ h0
    rintro c ⟨hinf, hcore, _, _, _, hsync, _⟩
    exact ⟨hinf, hcore, hsync⟩
  · intro h0
    have hae : volume {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional ∧
        Ramified.Landing.Synchronized c A ∧
        ¬ (ThickAt exceptional c ∧ Subexponential c ∧
          ∀ m : ℕ, Summable (fun U : ↑components ↦
            (1 + CenterPotential.reach c U) ^ (-((2 : ℝ) + ((m : ℝ) + 1)⁻¹))))} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp infiniteReturns_ae_typical)
      rintro c ⟨hinf, _, _, hnot⟩ htyp
      exact hnot (htyp hinf)
    refine measure_mono_null (fun c ⟨hinf, hcore, hsync⟩ ↦ ?_) (measure_union_null h0 hae)
    by_cases htyp : ThickAt exceptional c ∧ Subexponential c ∧
        ∀ m : ℕ, Summable (fun U : ↑components ↦
          (1 + CenterPotential.reach c U) ^ (-((2 : ℝ) + ((m : ℝ) + 1)⁻¹)))
    · left
      have hna : ¬ Ample c := hcore.2.2.2.2.2.2
      exact ⟨hinf, hcore, htyp.1, htyp.2.1, htyp.2.2, hsync,
        (divergence hinf).1, ⟨β, hβ, hpow c hinf⟩,
        nonAmple_good_return_obstruction hna,
        fun L hL ↦ nonAmple_prefix_gap_obstruction hinf hna hL,
        fun L hL ↦ nonAmple_prefix_clearance_obstruction hinf hna hL,
        fun L hL ↦ Pushforward.Rings.obstruction hinf hL hna⟩
    · exact Or.inr ⟨hinf, hcore, hsync, htyp⟩

end
end MandelbrotArea.Periods
