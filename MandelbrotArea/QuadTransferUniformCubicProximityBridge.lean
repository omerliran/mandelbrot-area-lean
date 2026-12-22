module

public import MandelbrotArea.QuadTransferCubicPrefixProximityBridge
public import MandelbrotArea.RescaleBranchRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# T-Free Uniform Cubic Signed-Prefix and Ramified.reach Proximity Obstructions (Pass 31)

This module eliminates the explicit uniform bound `T` on `critical n` from Pass 30's
cubic signed-prefix obstruction via `RescalePowerDisk.on_inner`, and pits
`RescaleBranchRadius.radius` (`Ramified.reach`) against Pass 29–30's Cauchy–Harnack
and `GoodScale`-chain upper bounds:

1. **Universal `T`-Free Inner-Disk Bound on `critical n` (No `¬Ample`, No `∀ᶠ n`):**
   - `proximity_le_norm`: `proximity c n ≤ ‖c‖` (since `0` is always a period-`1` center).
   - `deep_inner_critical_norm_le_four_div`: via `Powers.on_inner`, for any `A ≥ 1`, `δ > 0`,
     `Q ≥ 1`, there is `B ≥ 1` such that for every `c ∈ M  attracting` and every `n ≥ 1` with
     `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`, every `a ∈ ball c (proximity c n / (1 + δ))`
     satisfies `critical n a ≠ 0 ∧ ‖critical n a‖ ≤ 4 / Q`.
2. **Completely `T`-Free, Unconditional Cauchy–Harnack & Cubic Signed-Prefix Bounds:**
   - `deep_return_critical_deriv_sq_uniform_bound`:
     `(‖deriv (critical n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ (352 / Q) * ‖critical n c‖`.
   - `deep_return_critical_dyn_uniform_bound`:
     `(‖deriv (critical n) c‖ * (proximity c n / (1 + δ))) ^ 2 * ‖dyn c n‖ ≤ (176 / Q) * ‖dyn c (n + 1)‖`.
   - `deep_return_signed_prefix_cubic_uniform_small`: for every `ε > 0`, there is `B ≥ 1`
     such that for EVERY `InfiniteReturns c` and EVERY `n ≥ 1` with
     `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`,
     `‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε`.
3. **`Ramified.reach` Continuation-Radius Obstructions (`RescaleBranchRadius.radius`):**
   - `deep_return_reach_signed_prefix_cubic_uniform_small` (unconditional, `T`-free, `¬Ample`-free).
   - `deep_model_reach_deriv_sq_bound_of_not_ample`.
   - `deep_goodScale_chain_reach_upper_bound_of_not_ample`.
4. **`T`-Free Coupled Obstruction & Two New Planar Zero-Area Criteria:**
   - `deep_return_coupled_gap_and_tfree_cubic_prefix_obstruction_of_not_ample`
   - `infiniteReturns_deep_model_reach_deriv_sq_violation_null`
   - `infiniteReturns_deep_goodScale_chain_reach_violation_null`
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real BigOperators

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Renorm.Recurrence
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Span.Branch
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Renorm.Visits.QuadTransfer.Bands.Test.Prefix
open Renorm.Visits.QuadTransfer.Bands.Test.Ratio

/-! ### 1. Universal `T`-Free Inner-Disk Bound on `critical n` -/

/-- Since `0` is a center of period `1 ≤ n + 1` (`critical 0 0 = 0`), the nearest-center
distance `proximity c n` is always bounded above by `‖c‖`. -/
public lemma proximity_le_norm (c : ℂ) (n : ℕ) : proximity c n ≤ ‖c‖ := by
  obtain ⟨G, hG, b⟩ := LocalSize.hit (show critical 0 0 = 0 from rfl)
  have hj : period G ≤ n + 1 :=
    (Nat.le_of_dvd (Nat.succ_pos 0) b).trans (Nat.succ_le_succ (Nat.zero_le n))
  have h := (closest_spec c n).2 G hj
  simpa [proximity, hG, dist_zero_right] using h

/-- Completely `T`-free, `¬Ample`-free inner-disk bound on `critical n` via
`RescalePowerDisk.on_inner`: for every `A ≥ 1`, `δ > 0`, `Q ≥ 1`, there is `B ≥ 1`
such that for every `c ∈ M` with `c ∉ attracting` and every `n ≥ 1` with
`Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`, every `a ∈ ball c (proximity c n / (1 + δ))`
satisfies `critical n a ≠ 0 ∧ ‖critical n a‖ ≤ 4 / Q`. -/
public theorem deep_inner_critical_norm_le_four_div
    {A δ Q : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hQ : 1 ≤ Q) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      c ∈ M → c ∉ attracting → 0 < n →
      Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
      ∀ a ∈ ball c (proximity c n / (1 + δ)),
        critical n a ≠ 0 ∧ ‖critical n a‖ ≤ 4 / Q := by
  obtain ⟨_, _, hOn⟩ := Powers.on_inner hA hδ
  obtain ⟨B, hB, hIn⟩ := hOn Q hQ
  refine ⟨B, hB, fun {c} {n} hcM hna hn hDeep hDyn a ha ↦ ?_⟩
  have hle : (1 + δ) * dist a c ≤ proximity c n := Powers.inside hδ ha
  obtain ⟨hne, hDeepA, _⟩ := hIn hna hDeep hDyn hle
  refine ⟨hne, ?_⟩
  have hc2 : ‖c‖ ≤ 2 := critical_bound hcM 0
  have hprox : proximity c n ≤ 2 := (proximity_le_norm c n).trans hc2
  have h1δ : 1 ≤ 1 + δ := by linarith
  have hdist : dist a c ≤ 2 := by
    have h1 : dist a c ≤ (1 + δ) * dist a c := le_mul_of_one_le_left dist_nonneg h1δ
    exact h1.trans (hle.trans hprox)
  have ha4 : ‖a‖ ≤ 4 := by
    have htri : ‖a‖ ≤ dist a c + ‖c‖ := by
      simpa [dist_eq_norm] using norm_le_norm_sub_add a c
    linarith
  have hQ0 : Q * ‖critical n a‖ ≤ ‖critical 0 a‖ := hDeepA 0 hn
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  rw [le_div_iff₀' hQpos]
  exact hQ0.trans (by simpa [critical] using ha4)

/-! ### 2. Completely `T`-Free, Unconditional Cauchy–Harnack & Cubic Signed-Prefix Bounds -/

/-- Completely `T`-free, `¬Ample`-free Cauchy–Harnack bound on `critical n` at
`Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scales (`n ≥ 1`):
`(‖deriv (critical n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ (352 / Q) * ‖critical n c‖`. -/
public theorem deep_return_critical_deriv_sq_uniform_bound
    {A δ Q : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hQ : 1 ≤ Q) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      c ∈ M → c ∉ attracting → 0 < n →
      Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
      (‖deriv (critical n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤
        (352 / Q) * ‖critical n c‖ := by
  obtain ⟨B, hB, hIn⟩ := deep_inner_critical_norm_le_four_div hA hδ hQ
  refine ⟨B, hB, fun {c} {n} hcM hna hn hDeep hDyn ↦ ?_⟩
  have h1δ : 0 < 1 + δ := by linarith
  have hR₀ : 0 < proximity c n / (1 + δ) := div_pos (proximity_pos hna n) h1δ
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hT : 0 < 4 / Q := by positivity
  have hsq := zero_free_ball_deriv_sq_le (critical_entire n) hR₀ hT
    (fun a ha ↦ (hIn hcM hna hn hDeep hDyn a ha).1)
    (fun a ha ↦ (hIn hcM hna hn hDeep hDyn a ha).2)
  have heq : 88 * (4 / Q) * ‖critical n c‖ = (352 / Q) * ‖critical n c‖ := by ring
  linarith

/-- Completely `T`-free, `¬Ample`-free dynamical-weighted Cauchy–Harnack bound on `critical n`
at `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scales (`n ≥ 1`):
`(‖deriv (critical n) c‖ * (proximity c n / (1 + δ))) ^ 2 * ‖dyn c n‖ ≤ (176 / Q) * ‖dyn c (n + 1)‖`. -/
public theorem deep_return_critical_dyn_uniform_bound
    {A δ Q : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hQ : 1 ≤ Q) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      c ∈ M → c ∉ attracting → 0 < n →
      Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
      (‖deriv (critical n) c‖ * (proximity c n / (1 + δ))) ^ 2 * ‖dyn c n‖ ≤
        (176 / Q) * ‖dyn c (n + 1)‖ := by
  obtain ⟨B, hB, hIn⟩ := deep_inner_critical_norm_le_four_div hA hδ hQ
  refine ⟨B, hB, fun {c} {n} hcM hna hn hDeep hDyn ↦ ?_⟩
  have h1δ : 0 < 1 + δ := by linarith
  have hR₀ : 0 < proximity c n / (1 + δ) := div_pos (proximity_pos hna n) h1δ
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hT : 0 < 4 / Q := by positivity
  have hcd := zero_free_ball_critical_dyn_bound hR₀ hT
    (fun a ha ↦ (hIn hcM hna hn hDeep hDyn a ha).1)
    (fun a ha ↦ (hIn hcM hna hn hDeep hDyn a ha).2)
  have heq : 44 * (4 / Q) * ‖dyn c (n + 1)‖ = (176 / Q) * ‖dyn c (n + 1)‖ := by ring
  linarith

/-- Completely `T`-free, `¬Ample`-free uniform smallness of the cubic signed-prefix–proximity
product at every `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale (`n ≥ 1`):
for every `ε > 0`, there exists `B ≥ 1` such that for EVERY `InfiniteReturns c` and
EVERY `n ≥ 1` with `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`,
`‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε`. -/
public theorem deep_return_signed_prefix_cubic_uniform_small
    {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      InfiniteReturns c → 0 < n →
      Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
      ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
          (proximity c n / (1 + δ)) ^ 2 ≤ ε := by
  let Q : ℝ := max 1 (176 * A / ε)
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  obtain ⟨B, hB, hIn⟩ := deep_inner_critical_norm_le_four_div hA hδ hQ
  refine ⟨B, hB, fun {c} {n} hinf hn hDeep hDyn ↦ ?_⟩
  have h1δ : 0 < 1 + δ := by linarith
  have hR₀ : 0 < proximity c n / (1 + δ) :=
    div_pos (proximity_pos hinf.exceptional_mem.2 n) h1δ
  have hT : 0 < 4 / Q := by positivity
  have hcub := zero_free_ball_signed_prefix_cubic_bound hR₀ hT hinf.nonzero
    (fun a ha ↦ (hIn hinf.exceptional_mem.1 hinf.exceptional_mem.2 hn hDeep hDyn a ha).1)
    (fun a ha ↦ (hIn hinf.exceptional_mem.1 hinf.exceptional_mem.2 hn hDeep hDyn a ha).2)
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hle1 : 44 * (4 / Q) * ‖dyn c (n + 1)‖ ≤ 176 * A / Q := by
    have hmul : 44 * (4 / Q) * ‖dyn c (n + 1)‖ ≤ 44 * (4 / Q) * A :=
      mul_le_mul_of_nonneg_left hDyn (by positivity)
    have heq : 44 * (4 / Q) * A = 176 * A / Q := by ring
    linarith
  have hle2 : 176 * A / Q ≤ ε := by
    rw [div_le_iff₀ hQpos]
    have hQge : 176 * A / ε ≤ Q := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hQge hε.le
    have h2 : ε * (176 * A / ε) = 176 * A := by field_simp [hε.ne']
    linarith
  exact hcub.trans (hle1.trans hle2)

/-! ### 3. `Ramified.reach` Continuation-Radius Obstructions (`RescaleBranchRadius.radius`) -/

/-- Completely `T`-free, `¬Ample`-free `Ramified.reach` cubic signed-prefix smallness:
at every `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale (`n ≥ 1`) of any
`InfiniteReturns c`, there exists a precritical witness `z` (`0 < ‖z‖ ≤ 100 * ‖critical n c‖`,
`(quad c)^[n + 1] z = 0`) whose continuation radius `Ramified.reach c z (n + 1)` satisfies
`‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 * (Ramified.reach c z (n + 1) / (1 + δ) ^ 2) ^ 2 ≤ ε`. -/
public theorem deep_return_reach_signed_prefix_cubic_uniform_small
    {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      InfiniteReturns c → 0 < n →
      Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
      ∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ ≤ 100 * ‖critical n c‖ ∧ (quad c)^[n + 1] z = 0 ∧
        proximity c n ≤ Ramified.reach c z (n + 1) ∧
        Ramified.reach c z (n + 1) ≤ (1 + δ) * proximity c n ∧
        ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
            (Ramified.reach c z (n + 1) / (1 + δ) ^ 2) ^ 2 ≤ ε := by
  obtain ⟨B₁, hB₁, hCub⟩ := deep_return_signed_prefix_cubic_uniform_small hA hδ hε
  obtain ⟨B₂, hB₂, hRad⟩ := Branch.radius hA hδ
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun {c} {n} hinf hn hDeep hDyn ↦ ?_⟩
  have hD1 : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeep i hi)
  have hD2 : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans (hDeep i hi)
  obtain ⟨z, hz0, hzle, hzends, hlo, hhi⟩ := hRad hinf.exceptional_mem.2 hDyn hD2
  have h1δ : 0 < 1 + δ := by linarith
  have hreach_le : Ramified.reach c z (n + 1) / (1 + δ) ^ 2 ≤ proximity c n / (1 + δ) := by
    rw [div_le_div_iff₀ (by positivity) h1δ]
    have heq : (1 + δ) * proximity c n * (1 + δ) = proximity c n * (1 + δ) ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right hhi h1δ.le
    linarith
  have hreach_nn : 0 ≤ Ramified.reach c z (n + 1) / (1 + δ) ^ 2 :=
    div_nonneg ((proximity_pos hinf.exceptional_mem.2 n).le.trans hlo) (by positivity)
  have hsq_le :
      (Ramified.reach c z (n + 1) / (1 + δ) ^ 2) ^ 2 ≤ (proximity c n / (1 + δ)) ^ 2 :=
    pow_le_pow_left₀ hreach_nn hreach_le 2
  have hbound :
      ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
          (Ramified.reach c z (n + 1) / (1 + δ) ^ 2) ^ 2 ≤
        ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
          (proximity c n / (1 + δ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le (by positivity)
  exact ⟨z, hz0, hzle, hzends, hlo, hhi, hbound.trans (hCub hinf hn hD1 hDyn)⟩

/-- `Ramified.reach` Cauchy–Harnack bound on `model n` at `Contacts.Deep` scales on
`InfiniteReturns c ∧ ¬Ample c`. -/
public theorem deep_model_reach_deriv_sq_bound_of_not_ample
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B T_m : ℝ, 1 ≤ B ∧ 1 ≤ T_m ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ ≤ 100 * ‖critical n c‖ ∧ (quad c)^[n + 1] z = 0 ∧
          proximity c n ≤ Ramified.reach c z (n + 1) ∧
          Ramified.reach c z (n + 1) ≤ (1 + δ) * proximity c n ∧
          (‖deriv (model n) c‖ * (Ramified.reach c z (n + 1) / (1 + δ) ^ 2)) ^ 2 ≤
            88 * T_m * ‖model n c‖ := by
  obtain ⟨B₁, T_m, hB₁, hTm, hMod⟩ := deep_model_deriv_sq_bound_of_not_ample hA hδ
  obtain ⟨B₂, hB₂, hRad⟩ := Branch.radius hA hδ
  refine ⟨max B₁ B₂, T_m, hB₁.trans (le_max_left _ _), hTm, fun {c} hinf hnotA ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  filter_upwards [hMod hna hnotA] with n hSq
  intro hDeep hDyn
  have hD1 : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeep i hi)
  have hD2 : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans (hDeep i hi)
  obtain ⟨z, hz0, hzle, hzends, hlo, hhi⟩ := hRad hna hDyn hD2
  have h1δ : 0 < 1 + δ := by linarith
  have hreach_le : Ramified.reach c z (n + 1) / (1 + δ) ^ 2 ≤ proximity c n / (1 + δ) := by
    rw [div_le_div_iff₀ (by positivity) h1δ]
    have heq : (1 + δ) * proximity c n * (1 + δ) = proximity c n * (1 + δ) ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right hhi h1δ.le
    linarith
  have hreach_nn : 0 ≤ Ramified.reach c z (n + 1) / (1 + δ) ^ 2 :=
    div_nonneg ((proximity_pos hna n).le.trans hlo) (by positivity)
  have hmul :
      ‖deriv (model n) c‖ * (Ramified.reach c z (n + 1) / (1 + δ) ^ 2) ≤
        ‖deriv (model n) c‖ * (proximity c n / (1 + δ)) :=
    mul_le_mul_of_nonneg_left hreach_le (norm_nonneg _)
  have hsq :
      (‖deriv (model n) c‖ * (Ramified.reach c z (n + 1) / (1 + δ) ^ 2)) ^ 2 ≤
        (‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hreach_nn) hmul 2
  exact ⟨z, hz0, hzle, hzends, hlo, hhi, hsq.trans (hSq hD1 hDyn)⟩

/-- Super-exponential `Ramified.reach` continuation-radius upper bound at the top of any
`(K, L, C)`-`GoodScale` chain that meets a `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`
return on `InfiniteReturns c ∧ ¬Ample c`. -/
public theorem deep_goodScale_chain_reach_upper_bound_of_not_ample
    {K ε A δ : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B T_m L C : ℝ, 1 ≤ B ∧ 1 ≤ T_m ∧ 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
        ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          ∀ {m : ℕ} (i : Fin (m + 1) → ℕ),
            0 < m → StrictMono i → i 0 = 0 → i (Fin.last m) = n →
            (∀ j : Fin m, GoodScale c K L C (i j.succ)) →
            ∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ ≤ 100 * ‖critical n c‖ ∧ (quad c)^[n + 1] z = 0 ∧
              proximity c n ≤ Ramified.reach c z (n + 1) ∧
              Ramified.reach c z (n + 1) ≤ (1 + δ) * proximity c n ∧
              ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m *
                  (Ramified.reach c z (n + 1) / (1 + δ) ^ 2)) ^ 2 ≤
                88 * T_m * ‖model n c‖ := by
  obtain ⟨B₁, T_m, L, C, hB₁, hTm, hL, hC, hUp⟩ :=
    deep_goodScale_chain_proximity_upper_bound_of_not_ample hK hε hA hδ
  obtain ⟨B₂, hB₂, hRad⟩ := Branch.radius hA hδ
  refine ⟨max B₁ B₂, T_m, L, C, hB₁.trans (le_max_left _ _), hTm, hL, hC,
    fun {c} hinf hnotA ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 : dyn c 1 ≠ 0 := hinf.nonzero 1
    rw [dyn_succ] at h1
    simp [critical, h0] at h1
  filter_upwards [hUp hinf hnotA] with n hP
  intro hDeep hDyn m i hm hmono hi0 hlast hgood
  have hD1 : Contacts.Deep c n B₁ := fun j hj ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeep j hj)
  have hD2 : Contacts.Deep c n B₂ := fun j hj ↦
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans (hDeep j hj)
  obtain ⟨z, hz0, hzle, hzends, hlo, hhi⟩ := hRad hna hDyn hD2
  have h1δ : 0 < 1 + δ := by linarith
  have hreach_le : Ramified.reach c z (n + 1) / (1 + δ) ^ 2 ≤ proximity c n / (1 + δ) := by
    rw [div_le_div_iff₀ (by positivity) h1δ]
    have heq : (1 + δ) * proximity c n * (1 + δ) = proximity c n * (1 + δ) ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right hhi h1δ.le
    linarith
  have hreach_nn : 0 ≤ Ramified.reach c z (n + 1) / (1 + δ) ^ 2 :=
    div_nonneg ((proximity_pos hna n).le.trans hlo) (by positivity)
  have hstretch_nn : 0 ≤ stretch c n 0 := by
    have hlast_eq : Fin.last m = (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m).succ := by
      ext
      simp [Fin.last]
      omega
    have hg : GoodScale c K L C n := by
      rw [← hlast, hlast_eq]
      exact hgood ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    have hn_pos : 0 < n := by
      rw [← hlast, ← hi0]
      exact hmono (Fin.pos_iff_ne_zero.mpr (by
        intro h
        have := congrArg Fin.val h
        simp [Fin.last] at this
        omega))
    have hdeepL : L * ‖critical n c‖ ≤ ‖critical 0 c‖ := hg.2.2.1 0 hn_pos
    have hcrit_pos : 0 < ‖critical n c‖ := by
      have h1 : dyn c (n + 1) ≠ 0 := hinf.nonzero (n + 1)
      rw [dyn_succ] at h1
      exact norm_pos_iff.mpr fun hz ↦ h1 (by simp [hz])
    have h1le : 1 ≤ ‖critical 0 c‖ / ‖critical n c‖ := by
      rw [one_le_div hcrit_pos]
      nlinarith [hL, hcrit_pos]
    exact Real.log_nonneg h1le
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hfac_nn : 0 ≤ (1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m := by positivity
  have hmul := mul_le_mul_of_nonneg_left hreach_le hfac_nn
  have hsq :
      ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m *
          (Ramified.reach c z (n + 1) / (1 + δ) ^ 2)) ^ 2 ≤
        ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m *
          (proximity c n / (1 + δ))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hfac_nn hreach_nn) hmul 2
  exact ⟨z, hz0, hzle, hzends, hlo, hhi, hsq.trans (hP hD1 hDyn i hm hmono hi0 hlast hgood)⟩

/-! ### 4. `T`-Free Coupled Obstruction & Two New Planar Zero-Area Criteria -/

/-- `T`-free upgrade of Pass 30's coupled dynamical-gap + parameter cubic signed-prefix
obstruction on `InfiniteReturns c ∧ ¬Ample c`: for any `A ≥ 1`, `δ > 0`, `ε > 0`,
there exists `B ≥ 1` such that eventually in `n`, `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`
simultaneously forces the `DeepReturnNull` dynamical-gap bound AND the `T`-free `ε`-smallness
`‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε`. -/
public theorem deep_return_coupled_gap_and_tfree_cubic_prefix_obstruction_of_not_ample
    {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (∀ R : ℝ, 0 < R → (∀ j < n, R ≤ dist (critical j c) (critical n c)) →
          R * ‖deriv (critical n) c‖ ^ 2 ≤
            4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8) ∧
        ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
            (proximity c n / (1 + δ)) ^ 2 ≤ ε := by
  obtain ⟨B, hB, hCub⟩ := deep_return_signed_prefix_cubic_uniform_small hA hδ hε
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hnotGap := not_frequently.mp fun h ↦
    hnotA (ample_of_frequently_deep_deriv_gap hinf hApos h)
  filter_upwards [hnotGap, eventually_ge_atTop 1] with n hG hn1
  intro hDeep hDyn
  exact ⟨fun R hR hgap ↦ le_of_not_gt fun hlt ↦ hG ⟨hDyn, R, hR, hgap, hlt⟩,
    hCub hinf (by omega) hDeep hDyn⟩

/-- Planar zero-area criterion for violating the `Ramified.reach` Cauchy–Harnack bound on
`model n` at `Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_model_reach_deriv_sq_violation_null
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ T_m : ℝ, 1 ≤ T_m ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
          Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
          ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 100 * ‖critical n c‖ → (quad c)^[n + 1] z = 0 →
            proximity c n ≤ Ramified.reach c z (n + 1) →
            Ramified.reach c z (n + 1) ≤ (1 + δ) * proximity c n →
            88 * T_m * ‖model n c‖ <
              (‖deriv (model n) c‖ * (Ramified.reach c z (n + 1) / (1 + δ) ^ 2)) ^ 2} = 0 := by
  obtain ⟨B, T_m, hB, hTm, hMod⟩ := deep_model_reach_deriv_sq_bound_of_not_ample hA hδ
  refine ⟨T_m, hTm, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, hall⟩, hEx⟩ :=
    ((hc.2 B hB).and_eventually (hMod hc.1 hna)).exists
  obtain ⟨z, hz0, hzle, hzends, hlo, hhi, hle⟩ := hEx hDeep hDyn
  exact (hall z hz0 hzle hzends hlo hhi).not_ge hle

/-- Planar zero-area criterion for violating the `GoodScale`-chain super-exponential
`Ramified.reach` upper bound at `Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_goodScale_chain_reach_violation_null
    {K ε A δ : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ T_m L C : ℝ, 1 ≤ T_m ∧ 6000 ≤ L ∧ 1 ≤ C ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
          Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
          ∃ (m : ℕ) (i : Fin (m + 1) → ℕ),
            0 < m ∧ StrictMono i ∧ i 0 = 0 ∧ i (Fin.last m) = n ∧
            (∀ j : Fin m, GoodScale c K L C (i j.succ)) ∧
            ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 100 * ‖critical n c‖ → (quad c)^[n + 1] z = 0 →
              proximity c n ≤ Ramified.reach c z (n + 1) →
              Ramified.reach c z (n + 1) ≤ (1 + δ) * proximity c n →
              88 * T_m * ‖model n c‖ <
                ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m *
                  (Ramified.reach c z (n + 1) / (1 + δ) ^ 2)) ^ 2} = 0 := by
  obtain ⟨B, T_m, L, C, hB, hTm, hL, hC, hUp⟩ :=
    deep_goodScale_chain_reach_upper_bound_of_not_ample hK hε hA hδ
  refine ⟨T_m, L, C, hTm, hL, hC, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, m, i, hm, hmono, hi0, hlast, hgood, hall⟩, hEx⟩ :=
    ((hc.2 B hB).and_eventually (hUp hc.1 hna)).exists
  obtain ⟨z, hz0, hzle, hzends, hlo, hhi, hle⟩ :=
    hEx hDeep hDyn i hm hmono hi0 hlast hgood
  exact (hall z hz0 hzle hzends hlo hhi).not_ge hle

end
end MandelbrotArea.Periods
