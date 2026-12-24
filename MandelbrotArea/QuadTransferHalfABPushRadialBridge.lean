module

public import MandelbrotArea.QuadTransferInfDynDichotomyBridge
public import MandelbrotArea.PushObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Half-A Linear Pushforward Condition & Half-B Radial Barrier-Root Mass Bridges (Pass 45)

This module sharpens both halves of Pass 44's `infiniteReturns_not_ample_inf_dyn_dichotomy`:

1. **Half A (`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`):**
   - `low_condition_linear_of_dyn_lower`: unconditionally, at every `Low c C n` scale (`C ≥ 1`),
     `Pushforward.condition c n ≤ C * ((n : ℝ) + 1) / η`.
2. **Half B (`inf_m ‖dyn c m‖ = 0` vs `Surgery.Circuit.radial_obstruction`):**
   - `low_barrier_roots_mass_pos_of_inf_dyn_zero_of_not_ample`: specializing
     `Surgery.Circuit.radial_obstruction` to `m = 0` (`(12 * scale 0 (n + 1)) ^ 0 = 1`) clashes
     with `‖dyn c (n + 1)‖ < B` along `Low c C (n + 1)`, forcing
     `0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)`.
   - `low_barrier_roots_nonempty_of_inf_dyn_zero_of_not_ample`: hence
     `(Surgery.Barrier.roots c (n + 1) B).Nonempty` at every sufficiently large `Low c C (n + 1)` scale!
   - `low_superpoly_dyn_forces_barrier_roots_mass_gt_of_not_ample`: general-`m` version using
     `Surgery.Circuit.scale m (n + 1) = 4 ^ (m + 1) * Real.sqrt (n + 2)`.
3. **Upgraded Exhaustive Dichotomy & Zero-Area Criteria:**
   - `infiniteReturns_not_ample_inf_dyn_dichotomy_v2`.
   - `infiniteReturns_inf_dyn_zero_empty_barrier_roots_null`.
   - `infiniteReturns_superpoly_low_bounded_barrier_mass_null`.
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
open Renorm.Visits.Rescaling.Span.Circuit
open Renorm.Visits.Rescaling.Span.ClusterPath

/-! ### 1. Half A: Linear Upper Bound on `Pushforward.condition c n` -/

/-- Unconditional Half-A bound: if `0 < η` and `η ≤ ‖dyn c m‖` for all `m`, then at every
`Low c C n` scale (`C ≥ 1`), `Pushforward.condition c n ≤ C * ((n : ℝ) + 1) / η`. -/
public theorem low_condition_linear_of_dyn_lower
    {c : ℂ} {η C : ℝ} {n : ℕ} (hη : 0 < η) (hC : 1 ≤ C)
    (hlow_dyn : ∀ m : ℕ, η ≤ ‖dyn c m‖) (hLow : Low c C n) :
    Pushforward.condition c n ≤ C * ((n : ℝ) + 1) / η := by
  have hsum : Pushforward.total n (Pushforward.invDyn c) ≤ ((n : ℝ) + 1) / η := by
    unfold Pushforward.total
    calc ∑ i ∈ Finset.range (n + 1), ‖Pushforward.invDyn c i‖
        ≤ ∑ _i ∈ Finset.range (n + 1), η⁻¹ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Pushforward.invDyn, norm_inv]
          exact inv_anti₀ hη (hlow_dyn i)
      _ = ((n : ℝ) + 1) / η := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hbd : ‖dyn c n‖ ≤ C := hLow.bounded
  have hCpos : 0 ≤ C := by linarith
  have htot_nonneg : 0 ≤ Pushforward.total n (Pushforward.invDyn c) :=
    Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  unfold Pushforward.condition
  calc ‖dyn c n‖ * Pushforward.total n (Pushforward.invDyn c)
      ≤ C * (((n : ℝ) + 1) / η) :=
        mul_le_mul hbd hsum htot_nonneg hCpos
    _ = C * ((n : ℝ) + 1) / η := by ring

/-! ### 2. Half B: `m = 0` & General-`m` Clashes with `Surgery.Circuit.radial_obstruction` -/

/-- Half-B `m = 0` clash with `Surgery.Circuit.radial_obstruction`: on `c ∉ attracting ∧ ¬Ample c`
with `inf_m ‖dyn c m‖ = 0`, for every `C ≥ 1` and `B ≥ 1`, eventually at every `Low c C (n + 1)`
scale, `0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)`. -/
public theorem low_barrier_roots_mass_pos_of_inf_dyn_zero_of_not_ample
    {c : ℂ} {C B : ℝ} (hnotAtt : c ∉ attracting) (hnotA : ¬Ample c)
    (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hinf0 : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      0 < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B) := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hRad := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Circuit.radial_obstruction hnotAtt hnotA hC hB 0)
  filter_upwards [hRad, low_dyn_tendsto_zero_of_inf_dyn_zero hC hBpos hinf0]
    with n hR hD hLow
  by_contra hle
  have hzero : Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B) ≤ (0 : ℕ) := by
    exact_mod_cast not_lt.mp hle
  have hge : B ≤ ‖dyn c (n + 1)‖ := by
    simpa only [pow_zero, one_mul] using hR hLow hzero
  exact hge.not_gt (hD hLow)

/-- Half-B corollary: on `c ∉ attracting ∧ ¬Ample c` with `inf_m ‖dyn c m‖ = 0`, for every
`C ≥ 1` and `B ≥ 1`, eventually `(Surgery.Barrier.roots c (n + 1) B).Nonempty` at every
`Low c C (n + 1)` scale. -/
public theorem low_barrier_roots_nonempty_of_inf_dyn_zero_of_not_ample
    {c : ℂ} {C B : ℝ} (hnotAtt : c ∉ attracting) (hnotA : ¬Ample c)
    (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hinf0 : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      (Surgery.Barrier.roots c (n + 1) B).Nonempty := by
  filter_upwards [low_barrier_roots_mass_pos_of_inf_dyn_zero_of_not_ample hnotAtt hnotA hC hB hinf0]
    with n hPos hLow
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have h0 := hPos hLow
  rw [hEmpty] at h0
  simp [Cluster.mass] at h0

/-- General-`m` radial barrier-root mass lower bound on `c ∉ attracting ∧ ¬Ample c`:
whenever `(12 * 4 ^ (m + 1) * Real.sqrt (n + 2)) ^ m * ‖dyn c (n + 1)‖ < B` at a
`Low c C (n + 1)` scale, we must have
`m < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B)`. -/
public theorem low_superpoly_dyn_forces_barrier_roots_mass_gt_of_not_ample
    {c : ℂ} {C B : ℝ} {m : ℕ} (hnotAtt : c ∉ attracting) (hnotA : ¬Ample c)
    (hC : 1 ≤ C) (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      (12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m * ‖dyn c (n + 1)‖ < B →
      m < Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B) := by
  have hRad := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Circuit.radial_obstruction hnotAtt hnotA hC hB m)
  filter_upwards [hRad] with n hR hLow hlt
  by_contra hle
  have hscale : 12 * Surgery.Circuit.scale m (n + 1) =
      12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2) := by
    unfold Surgery.Circuit.scale
    push_cast
    ring_nf
  have hge := hR hLow (not_lt.mp hle)
  rw [hscale] at hge
  exact hge.not_gt hlt

/-! ### 3. Upgraded Exhaustive Dichotomy & Zero-Area Criteria -/

/-- Upgraded exhaustive `inf_m ‖dyn c m‖` dichotomy on `InfiniteReturns c ∧ ¬Ample c`
(Pass 45): Half A now includes the linear `Pushforward.condition` upper bound, and Half B now
includes `(Surgery.Barrier.roots c (n + 1) B).Nonempty` at every `Low c C (n + 1)` scale. -/
public theorem infiniteReturns_not_ample_inf_dyn_dichotomy_v2
    {c : ℂ} (hinf : InfiniteReturns c) (hnotA : ¬Ample c) :
    (∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
      ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, Low c C n →
        η / (2 * C) ≤ ‖critical n c‖ ∧
        Pushforward.condition c n ≤ C * ((n : ℝ) + 1) / η) ∨
    (∀ C ε B M : ℝ, 1 ≤ C → 0 < ε → 1 ≤ B →
      ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
        ‖dyn c (n + 1)‖ < ε ∧ Contacts.gain c n < ε ∧
        M < Surgery.Barrier.total c (n + 1) B ∧
        (Surgery.Barrier.roots c (n + 1) B).Nonempty) := by
  by_cases hinf0 : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η
  · refine Or.inr fun C ε B M hC hε hB ↦ ?_
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
    filter_upwards
      [low_dyn_tendsto_zero_of_inf_dyn_zero hC hε hinf0,
       low_implies_gain_small_of_inf_dyn_zero_of_not_ample hinf.exceptional_mem hnotA hC hε hinf0,
       low_barrier_total_unbounded_of_inf_dyn_zero_of_not_ample hinf hnotA hC hBpos hinf0 (M := M),
       low_barrier_roots_nonempty_of_inf_dyn_zero_of_not_ample
         hinf.exceptional_mem.2 hnotA hC hB hinf0]
      with n hD hG hBar hNe hLow
    exact ⟨hD hLow, hG hLow, hBar hLow, hNe hLow⟩
  · push Not at hinf0
    obtain ⟨η, hη, hge⟩ := hinf0
    exact Or.inl ⟨η, hη, hge, fun C hC n hLow ↦
      ⟨low_critical_lower_of_dyn_lower hC hge hLow,
       low_condition_linear_of_dyn_lower hη hC hge hLow⟩⟩

/-- Planar zero-area criterion for `InfiniteReturns c` with `inf_m ‖dyn c m‖ = 0` having
empty `Surgery.Barrier.roots c (n + 1) B` at infinitely many `Low c C (n + 1)` scales. -/
public theorem infiniteReturns_inf_dyn_zero_empty_barrier_roots_null
    {C B : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) :
    volume {c : ℂ | InfiniteReturns c ∧
      (∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧ Surgery.Barrier.roots c (n + 1) B = ∅} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  have hEv :=
    low_barrier_roots_nonempty_of_inf_dyn_zero_of_not_ample
      hc.1.exceptional_mem.2 hna hC hB hc.2.1
  obtain ⟨n, ⟨hLow, hEmpty⟩, hNe⟩ := (hc.2.2.and_eventually hEv).exists
  have hne := hNe hLow
  rw [hEmpty] at hne
  exact Finset.not_nonempty_empty hne

/-- Planar zero-area criterion for `InfiniteReturns c` having infinitely many `Low c C (n + 1)`
scales with `(12 * 4 ^ (m + 1) * Real.sqrt (n + 2)) ^ m * ‖dyn c (n + 1)‖ < B` and
`Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B) ≤ m`. -/
public theorem infiniteReturns_superpoly_low_bounded_barrier_mass_null
    {C B : ℝ} {m : ℕ} (hC : 1 ≤ C) (hB : 1 ≤ B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧
        (12 * 4 ^ (m + 1) * Real.sqrt ((n : ℝ) + 2)) ^ m * ‖dyn c (n + 1)‖ < B ∧
        Cluster.mass (n + 1) (Surgery.Barrier.roots c (n + 1) B) ≤ m} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  have hEv :=
    low_superpoly_dyn_forces_barrier_roots_mass_gt_of_not_ample
      hc.1.exceptional_mem.2 hna hC hB (m := m)
  obtain ⟨n, ⟨hLow, hlt, hle⟩, hGt⟩ := (hc.2.and_eventually hEv).exists
  exact hle.not_gt (hGt hLow hlt)

end
end MandelbrotArea.Periods
