module

public import MandelbrotArea.QuadTransferUniformCubicProximityBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Multiple-Index T-Free Cubic Obstructions and Inverse-Derivative Series Collapse (Pass 32)

This module extends Pass 31's `T`-free uniform cubic signed-prefix obstructions in two
directions:

1. **Extension from `q = n` to Every Multiple `Powers.index n j = (j + 1) * (n + 1) - 1`:**
   - `deep_inner_critical_index_uniform_small`: combining `Powers.on_inner` with
     `Powers.sample_bound j`, for EVERY `j : ℕ`, `A ≥ 1`, `δ > 0`, `ε > 0`, there exists
     `B ≥ 1` such that for EVERY `c ∈ M  attracting` and EVERY `n ≥ 1` with
     `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`, every `a ∈ ball c (proximity c n / (1 + δ))`
     satisfies `‖critical (Powers.index n j) a‖ ≤ ε` (completely `T`-free and `¬Ample`-free).
   - `deep_index_critical_deriv_sq_uniform_small_of_not_ample`: combining this with
     `Powers.barrier (j + 1)` and Pass 29's `zero_free_ball_deriv_sq_le`, on
     `c ∈ M  attracting ∧ ¬Ample c`, eventually
     `(‖deriv (critical (Powers.index n j)) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ ε * ‖critical (Powers.index n j) c‖`.
   - `deep_index_signed_prefix_cubic_uniform_small_of_not_ample`: combining with
     `Powers.disk (j + 1)` (`‖dyn c ((j + 1) * (n + 1))‖ ≤ T_d`) and Pass 30's
     `zero_free_ball_signed_prefix_cubic_bound`, on `InfiniteReturns c ∧ ¬Ample c`,
     eventually
     `‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 * ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε`.
   - `deep_index_reach_signed_prefix_cubic_uniform_small_of_not_ample`: `Ramified.reach`
     upgrade via `RescaleBranchRadius.radius`.

2. **Pitting Pass 31's Unconditional Cubic Smallness Against Non-Vanishing Signed Prefixes & `HasSum`:**
   - `deep_return_dyn_cube_proximity_sq_small_of_prefix_lower`: whenever
     `η ≤ ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖`, Pass 31's unconditional bound forces
     `‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε` (and likewise for `Ramified.reach`).
   - `deep_return_dyn_cube_proximity_sq_small_of_hasSum_ne_zero`: if
     `HasSum (fun j ↦ (dyn c j)⁻¹) s` with `s ≠ 0`, then eventually at every
     `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale,
     `‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε`.
   - `deep_return_signed_prefix_small_of_dyn_cube_proximity_lower`: contrapositively,
     any lower bound `c₀ ≤ ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2` unconditionally
     forces `‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤ ε` — no `¬Ample` needed!
   - `not_hasSum_ne_zero_of_frequently_deep_dyn_cube_proximity_lower`: hence any
     `InfiniteReturns c` with `c₀ ≤ ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2` at
     arbitrarily deep `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scales CANNOT have
     `HasSum (fun j ↦ (dyn c j)⁻¹) s` for ANY `s ≠ 0`.

3. **Two New `T`-Free Multiple-Index Planar Zero-Area Criteria:**
   - `infiniteReturns_deep_index_signed_prefix_cubic_violation_null`
   - `infiniteReturns_deep_index_reach_signed_prefix_cubic_violation_null`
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

/-! ### 1. Extension of `T`-Free Uniform Smallness to Every Multiple `Powers.index n j` -/

/-- Completely `T`-free, `¬Ample`-free inner-disk uniform smallness for `critical (Powers.index n j)`:
for every `j : ℕ`, `A ≥ 1`, `δ > 0`, `ε > 0`, there exists `B ≥ 1` such that for every
`c ∈ M  attracting` and every `n ≥ 1` with `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A`,
every `a ∈ ball c (proximity c n / (1 + δ))` satisfies `‖critical (Powers.index n j) a‖ ≤ ε`. -/
public theorem deep_inner_critical_index_uniform_small
    {j : ℕ} {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      c ∈ M → c ∉ attracting → 0 < n →
      Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
      ∀ a ∈ ball c (proximity c n / (1 + δ)),
        ‖critical (Powers.index n j) a‖ ≤ ε := by
  obtain ⟨L, hL, hOn⟩ := Powers.on_inner hA hδ
  obtain ⟨B_s, T_s, hBs, hTs, hSam⟩ := Powers.sample_bound j hL
  let Q : ℝ := max B_s (4 * T_s / ε)
  have hQ : 1 ≤ Q := hBs.trans (le_max_left _ _)
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  obtain ⟨B, hB, hIn⟩ := hOn Q hQ
  refine ⟨B, hB, fun {c} {n} hcM hna hn hDeep hDyn a ha ↦ ?_⟩
  have hle : (1 + δ) * dist a c ≤ proximity c n := Powers.inside hδ ha
  obtain ⟨hne, hDeepA, hDynA⟩ := hIn hna hDeep hDyn hle
  have hDeepBs : Contacts.Deep a n B_s := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeepA i hi)
  have hcrit_idx : ‖critical (Powers.index n j) a‖ ≤ T_s * ‖critical n a‖ :=
    (hSam hne hDeepBs hDynA).1
  have hc2 : ‖c‖ ≤ 2 := critical_bound hcM 0
  have hprox : proximity c n ≤ 2 := (proximity_le_norm c n).trans hc2
  have h1δ : 1 ≤ 1 + δ := by linarith
  have hdist : dist a c ≤ 2 :=
    (le_mul_of_one_le_left dist_nonneg h1δ).trans (hle.trans hprox)
  have ha4 : ‖a‖ ≤ 4 := by
    have htri : ‖a‖ ≤ dist a c + ‖c‖ := by
      simpa [dist_eq_norm] using norm_le_norm_sub_add a c
    linarith
  have hcrit_n : ‖critical n a‖ ≤ 4 / Q := by
    rw [le_div_iff₀' hQpos]
    exact (hDeepA 0 hn).trans (by simpa [critical] using ha4)
  have hTs_pos : 0 < T_s := lt_of_lt_of_le zero_lt_one hTs
  have h1 : T_s * ‖critical n a‖ ≤ 4 * T_s / Q := by
    have := mul_le_mul_of_nonneg_left hcrit_n hTs_pos.le
    have heq : T_s * (4 / Q) = 4 * T_s / Q := by ring
    linarith
  have h2 : 4 * T_s / Q ≤ ε := by
    rw [div_le_iff₀ hQpos]
    have hQge : 4 * T_s / ε ≤ Q := le_max_right _ _
    have hm := mul_le_mul_of_nonneg_left hQge hε.le
    have heq : ε * (4 * T_s / ε) = 4 * T_s := by field_simp [hε.ne']
    linarith
  exact hcrit_idx.trans (h1.trans h2)

/-- `T`-free Cauchy–Harnack smallness for `critical (Powers.index n j)` on `c ∈ M  attracting ∧ ¬Ample c`:
for every `j : ℕ`, `A ≥ 1`, `δ > 0`, `ε > 0`, there exists `B ≥ 1` such that eventually
at every `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale,
`(‖deriv (critical (Powers.index n j)) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ ε * ‖critical (Powers.index n j) c‖`. -/
public theorem deep_index_critical_deriv_sq_uniform_small_of_not_ample
    {j : ℕ} {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ M → c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (‖deriv (critical (Powers.index n j)) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤
          ε * ‖critical (Powers.index n j) c‖ := by
  have hε' : 0 < ε / 88 := by positivity
  obtain ⟨B₁, hB₁, hSmall⟩ := deep_inner_critical_index_uniform_small (j := j) hA hδ hε'
  obtain ⟨B₂, hB₂, hBar⟩ := Powers.barrier (j + 1) hA hδ
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun {c} hcM hna hnotA ↦ ?_⟩
  filter_upwards [hBar hna hnotA, eventually_ge_atTop 1] with n hB_n hn1
  intro hDeep hDyn
  have hD1 : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeep i hi)
  have hD2 : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans (hDeep i hi)
  have h1δ : 0 < 1 + δ := by linarith
  have hR₀ : 0 < proximity c n / (1 + δ) := div_pos (proximity_pos hna n) h1δ
  have hidx_lt : Powers.index n j < (j + 1) * (n + 1) := by
    rw [← Powers.index_succ]
    omega
  have hfree : ∀ a ∈ ball c (proximity c n / (1 + δ)), critical (Powers.index n j) a ≠ 0 := by
    intro a ha hzero
    have hlt : dist a c < proximity c n / (1 + δ) := mem_ball.mp ha
    have hmul : (1 + δ) * dist a c < proximity c n := by
      rwa [lt_div_iff₀ h1δ, mul_comm] at hlt
    exact (hB_n hD2 hDyn a (Powers.index n j) hidx_lt hzero).not_gt hmul
  have hsq := zero_free_ball_deriv_sq_le (critical_entire (Powers.index n j)) hR₀ hε' hfree
    (hSmall hcM hna (by omega) hD1 hDyn)
  have heq : 88 * (ε / 88) * ‖critical (Powers.index n j) c‖ = ε * ‖critical (Powers.index n j) c‖ := by ring
  linarith

/-- `T`-free cubic signed-prefix smallness at every multiple `Powers.index n j = (j + 1) * (n + 1) - 1`
on `InfiniteReturns c ∧ ¬Ample c`: for every `j : ℕ`, `A ≥ 1`, `δ > 0`, `ε > 0`,
there exists `B ≥ 1` such that eventually at every `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale,
`‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 * ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε`. -/
public theorem deep_index_signed_prefix_cubic_uniform_small_of_not_ample
    {j : ℕ} {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
            ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε := by
  obtain ⟨B_d, T_d, hBd, hTd, hDisk⟩ := Powers.disk (j + 1) hA hδ
  have hTd_pos : 0 < T_d := lt_of_lt_of_le zero_lt_one hTd
  have hε' : 0 < ε / (44 * T_d) := by positivity
  obtain ⟨B₁, hB₁, hSmall⟩ := deep_inner_critical_index_uniform_small (j := j) hA hδ hε'
  obtain ⟨B₂, hB₂, hBar⟩ := Powers.barrier (j + 1) hA hδ
  let B := max B_d (max B₁ B₂)
  refine ⟨B, hBd.trans (le_max_left _ _), fun {c} hinf hnotA ↦ ?_⟩
  have hcM : c ∈ M := hinf.exceptional_mem.1
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  filter_upwards [hBar hna hnotA, eventually_ge_atTop 1] with n hB_n hn1
  intro hDeep hDyn
  have hDd : Contacts.Deep c n B_d := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeep i hi)
  have hD1 : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)).trans
      (hDeep i hi)
  have hD2 : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)).trans
      (hDeep i hi)
  have h1δ : 0 < 1 + δ := by linarith
  have hR₀ : 0 < proximity c n / (1 + δ) := div_pos (proximity_pos hna n) h1δ
  have hidx_lt : Powers.index n j < (j + 1) * (n + 1) := by
    rw [← Powers.index_succ]
    omega
  have hfree : ∀ a ∈ ball c (proximity c n / (1 + δ)), critical (Powers.index n j) a ≠ 0 := by
    intro a ha hzero
    have hlt : dist a c < proximity c n / (1 + δ) := mem_ball.mp ha
    have hmul : (1 + δ) * dist a c < proximity c n := by
      rwa [lt_div_iff₀ h1δ, mul_comm] at hlt
    exact (hB_n hD2 hDyn a (Powers.index n j) hidx_lt hzero).not_gt hmul
  have hcub := zero_free_ball_signed_prefix_cubic_bound hR₀ hε' hinf.nonzero hfree
    (hSmall hcM hna (by omega) hD1 hDyn)
  have hself : (1 + δ) * dist c c ≤ proximity c n := by
    rw [dist_self, mul_zero]
    exact (proximity_pos hna n).le
  have hdyn_idx : ‖dyn c (Powers.index n j + 1)‖ ≤ T_d := by
    rw [Powers.index_succ]
    exact (hDisk hna hDd hDyn hself).1 (j + 1) le_rfl
  have hrhs : 44 * (ε / (44 * T_d)) * ‖dyn c (Powers.index n j + 1)‖ ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hdyn_idx (show 0 ≤ 44 * (ε / (44 * T_d)) by positivity)
    have heq : 44 * (ε / (44 * T_d)) * T_d = ε := by field_simp [hTd_pos.ne']
    linarith
  exact hcub.trans hrhs

/-- `Ramified.reach` upgrade of `deep_index_signed_prefix_cubic_uniform_small_of_not_ample`. -/
public theorem deep_index_reach_signed_prefix_cubic_uniform_small_of_not_ample
    {j : ℕ} {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ∃ z : ℂ, 0 < ‖z‖ ∧ ‖z‖ ≤ 100 * ‖critical n c‖ ∧ (quad c)^[n + 1] z = 0 ∧
          proximity c n ≤ Ramified.reach c z (n + 1) ∧
          Ramified.reach c z (n + 1) ≤ (1 + δ) * proximity c n ∧
          ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
              ‖dyn c (Powers.index n j)‖ ^ 3 * (Ramified.reach c z (n + 1) / (1 + δ) ^ 2) ^ 2 ≤ ε := by
  obtain ⟨B₁, hB₁, hCub⟩ :=
    deep_index_signed_prefix_cubic_uniform_small_of_not_ample (j := j) hA hδ hε
  obtain ⟨B₂, hB₂, hRad⟩ := Branch.radius hA hδ
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun {c} hinf hnotA ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  filter_upwards [hCub hinf hnotA] with n hC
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
  have hsq_le :
      (Ramified.reach c z (n + 1) / (1 + δ) ^ 2) ^ 2 ≤ (proximity c n / (1 + δ)) ^ 2 :=
    pow_le_pow_left₀ hreach_nn hreach_le 2
  have hbound :=
    mul_le_mul_of_nonneg_left hsq_le
      (show 0 ≤ ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
          ‖dyn c (Powers.index n j)‖ ^ 3 by positivity)
  exact ⟨z, hz0, hzle, hzends, hlo, hhi, hbound.trans (hC hD1 hDyn)⟩

/-! ### 2. Pitting Unconditional Cubic Smallness Against Signed-Prefix Lower Bounds & `HasSum` -/

/-- Whenever the signed prefix stays bounded below by `η > 0`, Pass 31's unconditional
`T`-free cubic smallness forces `‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε`
(no `¬Ample` needed). -/
public theorem deep_return_dyn_cube_proximity_sq_small_of_prefix_lower
    {A δ η ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      InfiniteReturns c → 0 < n →
      Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
      η ≤ ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ →
      ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε := by
  have hε' : 0 < η ^ 2 * ε := by positivity
  obtain ⟨B, hB, hCub⟩ := deep_return_signed_prefix_cubic_uniform_small hA hδ hε'
  refine ⟨B, hB, fun {c} {n} hinf hn hDeep hDyn hlow ↦ ?_⟩
  have hle := hCub hinf hn hDeep hDyn
  have hsq : η ^ 2 ≤ ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 :=
    pow_le_pow_left₀ hη.le hlow 2
  have hprod :
      η ^ 2 * (‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2) ≤ η ^ 2 * ε := by
    have h1 := mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 by positivity)
    linarith
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hη)).mp hprod

/-- If the inverse-derivative series converges to a nonzero sum `s ≠ 0`, then eventually
every `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale satisfies
`‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε` (no `¬Ample` needed). -/
public theorem deep_return_dyn_cube_proximity_sq_small_of_hasSum_ne_zero
    {c s : ℂ} {A δ ε : ℝ} (hinf : InfiniteReturns c)
    (hsum : HasSum (fun j ↦ (dyn c j)⁻¹) s) (hs : s ≠ 0)
    (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
      ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hη : 0 < ‖s‖ / 2 := half_pos hs_pos
  obtain ⟨B, hB, hSmall⟩ :=
    deep_return_dyn_cube_proximity_sq_small_of_prefix_lower hA hδ hη hε
  refine ⟨B, hB, ?_⟩
  have htend := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ n : ℕ in atTop, ‖s‖ / 2 ≤ ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ := by
    have hlt := htend.norm.eventually (eventually_gt_nhds (half_lt_self hs_pos))
    exact hlt.mono fun n hn ↦ le_of_lt hn
  filter_upwards [hev, eventually_ge_atTop 1] with n hlow hn1 hDeep hDyn
  exact hSmall hinf (by omega) hDeep hDyn hlow

/-- Contrapositive signed-prefix collapse: any lower bound
`c₀ ≤ ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2` (`c₀ > 0`) unconditionally forces
`‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤ ε` at sufficiently deep `Contacts.Deep` scales
(no `¬Ample` needed). -/
public theorem deep_return_signed_prefix_small_of_dyn_cube_proximity_lower
    {A δ c₀ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ},
      InfiniteReturns c → 0 < n →
      Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
      c₀ ≤ ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 →
      ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤ ε := by
  have hε' : 0 < ε ^ 2 * c₀ := by positivity
  obtain ⟨B, hB, hCub⟩ := deep_return_signed_prefix_cubic_uniform_small hA hδ hε'
  refine ⟨B, hB, fun {c} {n} hinf hn hDeep hDyn hlow ↦ ?_⟩
  have hle := hCub hinf hn hDeep hDyn
  have hsq : ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * c₀ ≤ ε ^ 2 * c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hlow
      (sq_nonneg ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖)
    linarith
  have hsq' : ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 ≤ ε ^ 2 :=
    (mul_le_mul_iff_left₀ hc₀).mp hsq
  exact le_of_sq_le_sq hsq' hε.le

/-- Any `InfiniteReturns c` parameter satisfying `c₀ ≤ ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2`
at arbitrarily deep `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scales CANNOT have
`HasSum (fun j ↦ (dyn c j)⁻¹) s` for ANY `s ≠ 0`. -/
public theorem not_hasSum_ne_zero_of_frequently_deep_dyn_cube_proximity_lower
    {c s : ℂ} {A δ c₀ : ℝ} (hinf : InfiniteReturns c)
    (hA : 1 ≤ A) (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hfreq : ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
      Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
      c₀ ≤ ‖dyn c n‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2)
    (hsum : HasSum (fun j ↦ (dyn c j)⁻¹) s) :
    s = 0 := by
  by_contra hs
  obtain ⟨B, hB, hev⟩ :=
    deep_return_dyn_cube_proximity_sq_small_of_hasSum_ne_zero hinf hsum hs hA hδ (half_pos hc₀)
  obtain ⟨n, ⟨hDeep, hDyn, hlow⟩, hup⟩ := ((hfreq B hB).and_eventually hev).exists
  have hlt := hup hDeep hDyn
  linarith

/-! ### 3. Two New `T`-Free Multiple-Index Planar Zero-Area Criteria -/

/-- Planar zero-area criterion for violating the `T`-free multiple-index cubic signed-prefix
bound at `Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_index_signed_prefix_cubic_violation_null
    {j : ℕ} {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        ε < ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
          ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2} = 0 := by
  obtain ⟨B, hB, hCub⟩ :=
    deep_index_signed_prefix_cubic_uniform_small_of_not_ample (j := j) hA hδ hε
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, hlt⟩, hle⟩ :=
    ((hc.2 B hB).and_eventually (hCub hc.1 hna)).exists
  exact hlt.not_ge (hle hDeep hDyn)

/-- Planar zero-area criterion for violating the `T`-free multiple-index `Ramified.reach`
cubic signed-prefix bound at `Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_index_reach_signed_prefix_cubic_violation_null
    {j : ℕ} {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 100 * ‖critical n c‖ → (quad c)^[n + 1] z = 0 →
          proximity c n ≤ Ramified.reach c z (n + 1) →
          Ramified.reach c z (n + 1) ≤ (1 + δ) * proximity c n →
          ε < ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
            ‖dyn c (Powers.index n j)‖ ^ 3 * (Ramified.reach c z (n + 1) / (1 + δ) ^ 2) ^ 2} = 0 := by
  obtain ⟨B, hB, hCub⟩ :=
    deep_index_reach_signed_prefix_cubic_uniform_small_of_not_ample (j := j) hA hδ hε
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, hall⟩, hEx⟩ :=
    ((hc.2 B hB).and_eventually (hCub hc.1 hna)).exists
  obtain ⟨z, hz0, hzle, hzends, hlo, hhi, hle⟩ := hEx hDeep hDyn
  exact (hall z hz0 hzle hzends hlo hhi).not_ge hle

end
end MandelbrotArea.Periods
