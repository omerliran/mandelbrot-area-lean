module

public import MandelbrotArea.QuadTransferZeroFreeCauchyBridge
public import MandelbrotArea.QuadTransferDensityNull
public import MandelbrotArea.DeepReturnNull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Cubic Dynamical Signed-Prefix and GoodScale-Chain Proximity Obstructions (Pass 30)

This module pits Pass 29's zero-free Cauchy–Harnack derivative-squared inequality
`(‖deriv f c‖ * R₀) ^ 2 ≤ 88 * T * ‖f c‖` against exact dynamical identities
(`Expansion.dyn_succ`, `Expansion.derivative_ratio`), `QuadTransferDensityNull.deriv_model_chain_lower_bound`,
and `DeepReturnNull.ample_of_frequently_deep_deriv_gap`:

1. **Exact Cubic-Dynamical & Signed-Prefix Cauchy–Harnack Bounds:**
   - `zero_free_ball_critical_dyn_bound`: on any zero-free bounded disk for `critical q`,
     `(‖deriv (critical q) c‖ * R₀) ^ 2 * ‖dyn c q‖ ≤ 44 * T * ‖dyn c (q + 1)‖`.
   - `zero_free_ball_signed_prefix_cubic_bound`: substituting
     `deriv (critical q) c / dyn c q = ∑ j ∈ range (q + 1), (dyn c j)⁻¹` gives
     `‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * R₀ ^ 2 ≤ 44 * T * ‖dyn c (q + 1)‖`.
   - `clear_disk_signed_prefix_cubic_bound`: specialization to any `clear c R₀ (q + 1)` disk.
2. **Unconditional `Contacts.Deep` Barrier & Return Cubic Signed-Prefix Obstructions on `¬Ample c`:**
   - `deep_barrier_signed_prefix_cubic_bound_of_not_ample`: at every sufficiently deep
     `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale on `InfiniteReturns c ∧ ¬Ample c`,
     for every `q < k * (n + 1)` bounded by `T` on `ball c (proximity c n / (1 + δ))`,
     `‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ 44 * T * ‖dyn c (q + 1)‖`.
   - `deep_return_signed_prefix_cubic_proximity_bound_of_not_ample`: `k = 1, q = n` specialization
     bounding the RHS uniformly by `44 * T * A`.
3. **Super-Exponential `proximity c n` Upper Bound on `GoodScale` Chains:**
   - `deep_goodScale_chain_proximity_upper_bound_of_not_ample`: pits
     `deep_model_deriv_sq_bound_of_not_ample` against `deriv_model_chain_lower_bound` to prove
     `((1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T_m * ‖model n c‖`
     whenever `n = i (Fin.last m)` is simultaneously the top of a length-`m` `GoodScale` chain
     and a `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` return on `InfiniteReturns c ∧ ¬Ample c`.
4. **Coupled Dynamical-Gap + Parameter Cubic-Prefix Obstruction & Three Zero-Area Criteria:**
   - `deep_return_coupled_gap_and_cubic_prefix_obstruction_of_not_ample`
   - `infiniteReturns_deep_barrier_signed_prefix_cubic_violation_null`
   - `infiniteReturns_deep_return_signed_prefix_cubic_violation_null`
   - `infiniteReturns_deep_goodScale_chain_proximity_violation_null`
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
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Renorm.Visits.QuadTransfer.Bands.Test.Prefix
open Renorm.Visits.QuadTransfer.Bands.Test.Ratio

/-! ### 1. Exact Cubic-Dynamical & Signed-Prefix Cauchy–Harnack Bounds -/

/-- On any zero-free bounded parameter disk `ball c R₀` for `critical q`, multiplying
Pass 29's Cauchy–Harnack inequality `(‖deriv (critical q) c‖ * R₀) ^ 2 ≤ 88 * T * ‖critical q c‖`
by `‖dyn c q‖` and applying `dyn_succ` (`dyn c (q + 1) = 2 * critical q c * dyn c q`) gives
`(‖deriv (critical q) c‖ * R₀) ^ 2 * ‖dyn c q‖ ≤ 44 * T * ‖dyn c (q + 1)‖`. -/
public theorem zero_free_ball_critical_dyn_bound
    {c : ℂ} {q : ℕ} {R₀ T : ℝ} (hR₀ : 0 < R₀) (hT : 0 < T)
    (hfree : ∀ w ∈ ball c R₀, critical q w ≠ 0)
    (hbd : ∀ w ∈ ball c R₀, ‖critical q w‖ ≤ T) :
    (‖deriv (critical q) c‖ * R₀) ^ 2 * ‖dyn c q‖ ≤ 44 * T * ‖dyn c (q + 1)‖ := by
  have hsq := zero_free_ball_deriv_sq_le (critical_entire q) hR₀ hT hfree hbd
  have hmul : (‖deriv (critical q) c‖ * R₀) ^ 2 * ‖dyn c q‖ ≤
      (88 * T * ‖critical q c‖) * ‖dyn c q‖ :=
    mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
  have hdyn : ‖dyn c (q + 1)‖ = 2 * ‖critical q c‖ * ‖dyn c q‖ := by
    rw [dyn_succ]
    simp
  rw [hdyn]
  linarith

/-- Substituting `Expansion.derivative_ratio` into `zero_free_ball_critical_dyn_bound`
yields the cubic signed-prefix obstruction on any zero-free bounded disk for `critical q`:
`‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * R₀ ^ 2 ≤ 44 * T * ‖dyn c (q + 1)‖`. -/
public theorem zero_free_ball_signed_prefix_cubic_bound
    {c : ℂ} {q : ℕ} {R₀ T : ℝ} (hR₀ : 0 < R₀) (hT : 0 < T)
    (hnz : ∀ j : ℕ, dyn c j ≠ 0)
    (hfree : ∀ w ∈ ball c R₀, critical q w ≠ 0)
    (hbd : ∀ w ∈ ball c R₀, ‖critical q w‖ ≤ T) :
    ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * R₀ ^ 2 ≤
      44 * T * ‖dyn c (q + 1)‖ := by
  have hcd := zero_free_ball_critical_dyn_bound hR₀ hT hfree hbd
  have hrat : ‖deriv (critical q) c‖ =
      ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ * ‖dyn c q‖ := by
    have h1 := congrArg norm (derivative_ratio hnz q)
    rw [norm_div] at h1
    exact (div_eq_iff (norm_ne_zero_iff.mpr (hnz q))).mp h1
  have hlhs :
      ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * R₀ ^ 2 =
        (‖deriv (critical q) c‖ * R₀) ^ 2 * ‖dyn c q‖ := by
    rw [hrat]
    ring
  linarith

/-- Specialization of `zero_free_ball_signed_prefix_cubic_bound` to any center-free disk
`clear c R₀ (q + 1)`. -/
public theorem clear_disk_signed_prefix_cubic_bound
    {c : ℂ} {q : ℕ} {R₀ T : ℝ} (hR₀ : 0 < R₀) (hT : 0 < T)
    (hnz : ∀ j : ℕ, dyn c j ≠ 0)
    (hclr : clear c R₀ (q + 1))
    (hbd : ∀ w ∈ ball c R₀, ‖critical q w‖ ≤ T) :
    ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * R₀ ^ 2 ≤
      44 * T * ‖dyn c (q + 1)‖ :=
  zero_free_ball_signed_prefix_cubic_bound hR₀ hT hnz
    (fun w hw ↦ hclr w hw q (Nat.lt_succ_self q)) hbd

/-! ### 2. Unconditional `Contacts.Deep` Barrier & Return Cubic Signed-Prefix Obstructions -/

/-- Unconditional on `InfiniteReturns c ∧ ¬Ample c`: at every sufficiently deep
`Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale, every `q < k * (n + 1)` bounded by `T` on
`ball c (proximity c n / (1 + δ))` satisfies the cubic signed-prefix bound
`‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ 44 * T * ‖dyn c (q + 1)‖`. -/
public theorem deep_barrier_signed_prefix_cubic_bound_of_not_ample
    {k : ℕ} {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ∀ (q : ℕ) (T : ℝ), q < k * (n + 1) → 0 < T →
          (∀ w ∈ ball c (proximity c n / (1 + δ)), ‖critical q w‖ ≤ T) →
          ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2 ≤
            44 * T * ‖dyn c (q + 1)‖ := by
  obtain ⟨B, hB, hBar⟩ := Powers.barrier k hA hδ
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  filter_upwards [hBar hna hnotA] with n hn
  intro hDeep hDyn q T hqk hT hbd
  have h1δ : 0 < 1 + δ := by linarith
  have hR₀ : 0 < proximity c n / (1 + δ) := div_pos (proximity_pos hna n) h1δ
  have hfree : ∀ w ∈ ball c (proximity c n / (1 + δ)), critical q w ≠ 0 := by
    intro w hw hzero
    have hlt : dist w c < proximity c n / (1 + δ) := mem_ball.mp hw
    have hmul : (1 + δ) * dist w c < proximity c n := by
      rwa [lt_div_iff₀ h1δ, mul_comm] at hlt
    exact (hn hDeep hDyn w q hqk hzero).not_gt hmul
  exact zero_free_ball_signed_prefix_cubic_bound hR₀ hT hinf.nonzero hfree hbd

/-- Return-scale (`k = 1`, `q = n`) specialization of `deep_barrier_signed_prefix_cubic_bound_of_not_ample`,
using `‖dyn c (n + 1)‖ ≤ A` to bound the right-hand side uniformly by `44 * T * A`. -/
public theorem deep_return_signed_prefix_cubic_proximity_bound_of_not_ample
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ∀ (T : ℝ), 0 < T →
          (∀ w ∈ ball c (proximity c n / (1 + δ)), ‖critical n w‖ ≤ T) →
          ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2 ≤
            44 * T * A := by
  obtain ⟨B, hB, hBar⟩ := deep_barrier_signed_prefix_cubic_bound_of_not_ample (k := 1) hA hδ
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  filter_upwards [hBar hinf hnotA] with n hn
  intro hDeep hDyn T hT hbd
  have hlt : n < 1 * (n + 1) := by omega
  have hle := hn hDeep hDyn n T hlt hT hbd
  have hrhs : 44 * T * ‖dyn c (n + 1)‖ ≤ 44 * T * A :=
    mul_le_mul_of_nonneg_left hDyn (by positivity)
  exact hle.trans hrhs

/-! ### 3. Pitting `deep_model_deriv_sq_bound_of_not_ample` Against `deriv_model_chain_lower_bound` -/

/-- Super-exponential `proximity c n` upper bound at the top of any `(K, L, C)`-`GoodScale`
chain that also meets a `Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` return on
`InfiniteReturns c ∧ ¬Ample c`. -/
public theorem deep_goodScale_chain_proximity_upper_bound_of_not_ample
    {K ε A δ : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B T_m L C : ℝ, 1 ≤ B ∧ 1 ≤ T_m ∧ 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
        ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          ∀ {m : ℕ} (i : Fin (m + 1) → ℕ),
            0 < m → StrictMono i → i 0 = 0 → i (Fin.last m) = n →
            (∀ j : Fin m, GoodScale c K L C (i j.succ)) →
            ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m *
                (proximity c n / (1 + δ))) ^ 2 ≤
              88 * T_m * ‖model n c‖ := by
  obtain ⟨B, T_m, hB, hTm, hModSq⟩ := deep_model_deriv_sq_bound_of_not_ample hA hδ
  obtain ⟨L, C, hL, hC, hChain⟩ := deriv_model_chain_lower_bound hK hε
  refine ⟨B, T_m, L, C, hB, hTm, hL, hC, fun {c} hinf hnotA ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hc2 : ‖c‖ ≤ 2 := critical_bound hinf.exceptional_mem.1 0
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 : dyn c 1 ≠ 0 := hinf.nonzero 1
    rw [dyn_succ] at h1
    simp [critical, h0] at h1
  filter_upwards [hModSq hna hnotA] with n hSq
  intro hDeep hDyn m i hm hmono hi0 hlast hgood
  have hlb : (1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m ≤ ‖deriv (model n) c‖ := by
    simpa only [hlast] using hChain i hc2 hc0 hm hmono hi0 hgood
  have h1δ : 0 < 1 + δ := by linarith
  have hR₀ : 0 ≤ proximity c n / (1 + δ) := (div_pos (proximity_pos hna n) h1δ).le
  have hmul :
      (1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m * (proximity c n / (1 + δ)) ≤
        ‖deriv (model n) c‖ * (proximity c n / (1 + δ)) :=
    mul_le_mul_of_nonneg_right hlb hR₀
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hstretch_nonneg : 0 ≤ stretch c n 0 := by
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
    have h0_lt_n : 0 < n := hn_pos
    have hdeepL : L * ‖critical n c‖ ≤ ‖critical 0 c‖ := hg.2.2.1 0 h0_lt_n
    have hcrit_pos : 0 < ‖critical n c‖ := by
      have h1 : dyn c (n + 1) ≠ 0 := hinf.nonzero (n + 1)
      rw [dyn_succ] at h1
      exact norm_pos_iff.mpr fun hz ↦ h1 (by simp [hz])
    have h1le : 1 ≤ ‖critical 0 c‖ / ‖critical n c‖ := by
      rw [one_le_div hcrit_pos]
      nlinarith [hL, hcrit_pos]
    exact Real.log_nonneg h1le
  have hnonneg :
      0 ≤ (1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m * (proximity c n / (1 + δ)) := by
    positivity
  have hsq_le :
      ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m * (proximity c n / (1 + δ))) ^ 2 ≤
        (‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2 :=
    pow_le_pow_left₀ hnonneg hmul 2
  exact hsq_le.trans (hSq hDeep hDyn)

/-! ### 4. Coupled Dynamical-Gap + Parameter Cubic Signed-Prefix Obstruction -/

/-- Simultaneous dynamical-gap (`DeepReturnNull`) and parameter cubic signed-prefix
(`QuadTransferZeroFreeCauchyBridge`) obstruction at every sufficiently deep
`Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` return on `InfiniteReturns c ∧ ¬Ample c`. -/
public theorem deep_return_coupled_gap_and_cubic_prefix_obstruction_of_not_ample
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (∀ R : ℝ, 0 < R → (∀ j < n, R ≤ dist (critical j c) (critical n c)) →
          R * ‖deriv (critical n) c‖ ^ 2 ≤
            4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8) ∧
        (∀ T : ℝ, 0 < T → (∀ w ∈ ball c (proximity c n / (1 + δ)), ‖critical n w‖ ≤ T) →
          ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2 ≤
            44 * T * A) := by
  obtain ⟨B, hB, hCub⟩ := deep_return_signed_prefix_cubic_proximity_bound_of_not_ample hA hδ
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hnotGap := not_frequently.mp fun h ↦
    hnotA (ample_of_frequently_deep_deriv_gap hinf hApos h)
  filter_upwards [hnotGap, hCub hinf hnotA] with n hG hC
  intro hDeep hDyn
  refine ⟨fun R hR hgap ↦ le_of_not_gt fun hlt ↦ hG ⟨hDyn, R, hR, hgap, hlt⟩, hC hDeep hDyn⟩

/-! ### 5. Three New Planar Zero-Area Criteria -/

/-- Planar zero-area criterion for violating the cubic signed-prefix barrier bound at
`Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_barrier_signed_prefix_cubic_violation_null
    {k : ℕ} {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        ∃ (q : ℕ) (T : ℝ), q < k * (n + 1) ∧ 0 < T ∧
          (∀ w ∈ ball c (proximity c n / (1 + δ)), ‖critical q w‖ ≤ T) ∧
          44 * T * ‖dyn c (q + 1)‖ <
            ‖∑ j ∈ Finset.range (q + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c q‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2} = 0 := by
  obtain ⟨B, hB, hCub⟩ := deep_barrier_signed_prefix_cubic_bound_of_not_ample (k := k) hA hδ
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, q, T, hqk, hT, hbd, hlt⟩, hle⟩ :=
    ((hc.2 B hB).and_eventually (hCub hc.1 hna)).exists
  exact hlt.not_ge (hle hDeep hDyn q T hqk hT hbd)

/-- Planar zero-area criterion for violating the return-scale (`q = n`) cubic signed-prefix
proximity bound at `Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_return_signed_prefix_cubic_violation_null
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
        Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
        ∃ T : ℝ, 0 < T ∧
          (∀ w ∈ ball c (proximity c n / (1 + δ)), ‖critical n w‖ ≤ T) ∧
          44 * T * A <
            ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2} = 0 := by
  obtain ⟨B, hB, hCub⟩ := deep_return_signed_prefix_cubic_proximity_bound_of_not_ample hA hδ
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, T, hT, hbd, hlt⟩, hle⟩ :=
    ((hc.2 B hB).and_eventually (hCub hc.1 hna)).exists
  exact hlt.not_ge (hle hDeep hDyn T hT hbd)

/-- Planar zero-area criterion for violating the super-exponential `GoodScale`-chain
`proximity c n` upper bound at `Contacts.Deep` scales. -/
public theorem infiniteReturns_deep_goodScale_chain_proximity_violation_null
    {K ε A δ : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hA : 1 ≤ A) (hδ : 0 < δ) :
    ∃ T_m L C : ℝ, 1 ≤ T_m ∧ 6000 ≤ L ∧ 1 ≤ C ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∀ B : ℝ, 1 ≤ B → ∃ᶠ n : ℕ in atTop,
          Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A ∧
          ∃ (m : ℕ) (i : Fin (m + 1) → ℕ),
            0 < m ∧ StrictMono i ∧ i 0 = 0 ∧ i (Fin.last m) = n ∧
            (∀ j : Fin m, GoodScale c K L C (i j.succ)) ∧
            88 * T_m * ‖model n c‖ <
              ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε * stretch c n 0)) ^ m *
                (proximity c n / (1 + δ))) ^ 2} = 0 := by
  obtain ⟨B, T_m, L, C, hB, hTm, hL, hC, hUp⟩ :=
    deep_goodScale_chain_proximity_upper_bound_of_not_ample hK hε hA hδ
  refine ⟨T_m, L, C, hTm, hL, hC, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDeep, hDyn, m, i, hm, hmono, hi0, hlast, hgood, hlt⟩, hle⟩ :=
    ((hc.2 B hB).and_eventually (hUp hc.1 hna)).exists
  exact hlt.not_ge (hle hDeep hDyn i hm hmono hi0 hlast hgood)

end
end MandelbrotArea.Periods
