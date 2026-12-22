module

public import MandelbrotArea.SignedPrefixNull
public import MandelbrotArea.RescaleSignedSamples
public import MandelbrotArea.RimReturnGapPairs
public import MandelbrotArea.RimReturnGapFlatQuiet
public import MandelbrotArea.RimReturnGapLocalCoverage
public import MandelbrotArea.RimReturnGapNested
public import MandelbrotArea.RimReturnGapLeapGain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Signed-Rescaling Budgets, Proximity Rigidity, and Rim-Return Gap Zero-Area Criteria

This module strengthens `SignedPrefixNull` by connecting the signed-rescaling
proximity-drop theory (`RescaleSignedSamples`, `RescaleSignedBudget`) and the
rim-return gap obstruction hierarchy (`RimReturnGapPairs`, `RimReturnGapFlatQuiet`,
`RimReturnGapLocalCoverage`, `RimReturnGapNested`, `RimReturnGapLeapGain`) directly
to planar measure zero of `InfiniteReturns` parameters:

1. `canonicalBudget`, `canonicalBudget_pos`, `canonicalBudget_spec`,
   `canonicalBudget_mono`, `budget_of_weight_sum`:
   explicit canonical and `ℓ¹` weight-sum constructions of `Signed.Budget c m T`,
   eliminating the need to construct `Budget` by hand.
2. `infiniteReturns_signed_budget_proximity_drop_null`,
   `infiniteReturns_canonical_budget_proximity_drop_null`,
   `infiniteReturns_fixed_shift_proximity_drop_null`:
   budget-free and fixed-shift proximity-drop zero-area criteria.
3. `nonAmple_finite_horizon_proximity_obstruction`:
   every non-ample `InfiniteReturns` parameter exhibits uniform finite-horizon
   proximity rigidity across `[n - 1, n + 1 + M]` along infinitely many arbitrarily
   deep bounded-multiplier shielded returns.
4. `infiniteReturns_no_persistentPairs_null`,
   `infiniteReturns_guided_gain_null`,
   `infiniteReturns_scaled_gain_null`,
   `infiniteReturns_relative_record_gain_null`,
   `infiniteReturns_unnested_shielded_gain_null`,
   `infiniteReturns_unnested_guided_gain_null`,
   `infiniteReturns_leap_small_deriv_or_gain_null`:
   unconditional zero-area criteria eliminating non-paired, guided-gain,
   scaled/relative-record-gain, unnested-gain, and leap-gain `InfiniteReturns` loci.
5. `infiniteReturns_null_iff_signed_rescaling_obstruction`:
   exact equivalence strengthening `infiniteReturns_null_iff_typical_synchronized_signed_obstruction`
   with `PersistentPairs`, uniform `Slow ∧ Both` pairs, uniform finite-horizon
   signed-rescaling proximity rigidity, guided-return quietness, nested-return
   obstructions, and leap-gain obstructions.
-/

open Set Filter MeasureTheory Metric
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Recurrence Renorm.Contraction Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling Renorm.Visits.Rescaling.Span Renorm.Visits.Rescaling.Span.Signed
open Renorm.Visits.Rescaling.Growth
open Ramified Ramified.Landing Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment

/-- Canonical signed-rescaling budget `T ≥ 1` valid for all `i ≤ m`. -/
@[expose] public def canonicalBudget (c : ℂ) (m : ℕ) : ℝ :=
  max 1 (max ((Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    fun i ↦ ‖signedMoment c 1 i‖) (2 * Real.sqrt (energy c m)))

/-- `canonicalBudget c m ≥ 1`. -/
public lemma one_le_canonicalBudget (c : ℂ) (m : ℕ) : 1 ≤ canonicalBudget c m :=
  le_max_left _ _

/-- Positivity of `canonicalBudget c m`. -/
public lemma canonicalBudget_pos (c : ℂ) (m : ℕ) : 0 < canonicalBudget c m :=
  lt_of_lt_of_le one_pos (one_le_canonicalBudget c m)

/-- `canonicalBudget c m` satisfies `Signed.Budget c m (canonicalBudget c m)`. -/
public theorem canonicalBudget_spec (c : ℂ) (m : ℕ) :
    Budget c m (canonicalBudget c m) := by
  refine ⟨canonicalBudget_pos c m, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    exact (Finset.le_sup' (f := fun j ↦ ‖signedMoment c 1 j‖) hmem).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hle : 2 * Real.sqrt (energy c m) ≤ canonicalBudget c m :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hsq : (2 * Real.sqrt (energy c m)) ^ 2 ≤ (canonicalBudget c m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have h4 : (2 * Real.sqrt (energy c m)) ^ 2 = 4 * energy c m := by
      rw [mul_pow, Real.sq_sqrt (energy_nonneg c m)]
      norm_num
    linarith

/-- Monotonicity of `canonicalBudget c m` in `m`. -/
public lemma canonicalBudget_mono (c : ℂ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    canonicalBudget c m₁ ≤ canonicalBudget c m₂ := by
  unfold canonicalBudget
  refine max_le (le_max_left _ _) (max_le ?_ ?_)
  · refine (Finset.sup'_le _ _ fun i hi ↦ ?_).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hi' : i ∈ Finset.range (m₂ + 1) :=
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right h 1))
    exact Finset.le_sup' (f := fun j ↦ ‖signedMoment c 1 j‖) hi'
  · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy_le c h))
      (by norm_num : (0 : ℝ) ≤ 2)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Pure `ℓ¹` weight-sum bound implying `Signed.Budget c m T`. -/
public theorem budget_of_weight_sum (c : ℂ) (m : ℕ) {T : ℝ} (hT : 0 < T)
    (hsum : 2 * ∑ i ∈ Finset.range m, ‖weightAt c i‖ ≤ T) :
    Budget c m T := by
  have hS_nonneg : 0 ≤ ∑ i ∈ Finset.range m, ‖weightAt c i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨hT, ?_, ?_⟩
  · intro i hi
    have hnorm : ‖signedMoment c 1 i‖ ≤ ∑ j ∈ Finset.range i, ‖weightAt c j‖ := by
      simpa [signedMoment] using (norm_sum_le (Finset.range i) (fun j ↦ weightAt c j))
    have hsub : ∑ j ∈ Finset.range i, ‖weightAt c j‖ ≤ ∑ j ∈ Finset.range m, ‖weightAt c j‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) (fun _ _ _ ↦ norm_nonneg _)
    linarith
  · have hsq_le : energy c m ≤ (∑ i ∈ Finset.range m, ‖weightAt c i‖) ^ 2 := by
      rw [energy]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    have hT2 : (2 * ∑ i ∈ Finset.range m, ‖weightAt c i‖) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    nlinarith

/-- Signed-rescaling `Budget` proximity-drop zero-area criterion. -/
public theorem infiniteReturns_signed_budget_proximity_drop_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ A B C : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ C → ∃ K r : ℝ, 0 < K ∧ 0 < r ∧
        ∀ᶠ n in atTop, ‖critical n c‖ < r → ‖dyn c (n + 1)‖ ≤ A → Shielded c n B →
          ∃ m T, Budget c m T ∧ C * T * ‖critical n c‖ ^ 2 ≤ 1 ∧
            ‖dyn c (m + 1)‖ ≤ K ∧
            (1 + δ) * proximity c (n + 1 + m) ≤ proximity c (n - 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, δ, hδ, h⟩
  exact ⟨hinf, Signed.coverage hinf hδ h⟩

/-- `Budget`-free signed-rescaling proximity-drop zero-area criterion using
`canonicalBudget c m`. -/
public theorem infiniteReturns_canonical_budget_proximity_drop_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ A B C : ℝ, 1 ≤ A → 1 ≤ B → 1 ≤ C → ∃ K r : ℝ, 0 < K ∧ 0 < r ∧
        ∀ᶠ n in atTop, ‖critical n c‖ < r → ‖dyn c (n + 1)‖ ≤ A → Shielded c n B →
          ∃ m : ℕ, C * canonicalBudget c m * ‖critical n c‖ ^ 2 ≤ 1 ∧
            ‖dyn c (m + 1)‖ ≤ K ∧
            (1 + δ) * proximity c (n + 1 + m) ≤ proximity c (n - 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_signed_budget_proximity_drop_null
  rintro c ⟨hinf, δ, hδ, h⟩
  refine ⟨hinf, δ, hδ, fun A B C hA hB hC ↦ ?_⟩
  obtain ⟨K, r, hK, hr, hev⟩ := h A B C hA hB hC
  refine ⟨K, r, hK, hr, hev.mono fun n hn hcr hd hsh ↦ ?_⟩
  obtain ⟨m, hCT, hdm, hprox⟩ := hn hcr hd hsh
  exact ⟨m, canonicalBudget c m, canonicalBudget_spec c m, hCT, hdm, hprox⟩

/-- Completely `Budget`-free and `K`-free fixed-shift proximity-drop zero-area criterion:
if a single fixed shift `m` eventually drops `proximity` by `1 + δ` on small
bounded-multiplier shielded returns, then `c` is `Ample`. -/
public theorem ample_of_fixed_shift_proximity_drop {c : ℂ} {δ : ℝ} {m : ℕ}
    (hinf : InfiniteReturns c) (hδ : 0 < δ)
    (h : ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ n in atTop, ‖critical n c‖ < r → ‖dyn c (n + 1)‖ ≤ A → Shielded c n B →
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c (n - 1)) :
    Ample c := by
  refine Signed.coverage hinf hδ fun A B C hA hB hC ↦ ?_
  obtain ⟨r₀, hr₀, hev⟩ := h A B hA hB
  let T := canonicalBudget c m
  have hT : 0 < T := canonicalBudget_pos c m
  have hCT : 0 < C * T := mul_pos (lt_of_lt_of_le one_pos hC) hT
  let r := min r₀ (1 / Real.sqrt (C * T))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  refine ⟨‖dyn c (m + 1)‖ + 1, r, by positivity, hr, hev.mono fun n hn hcr hd hsh ↦ ?_⟩
  have hcr0 : ‖critical n c‖ < r₀ := lt_of_lt_of_le hcr (min_le_left _ _)
  have hcr1 : ‖critical n c‖ ≤ 1 / Real.sqrt (C * T) := (lt_of_lt_of_le hcr (min_le_right _ _)).le
  have hsq : ‖critical n c‖ ^ 2 ≤ 1 / (C * T) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hcr1 2
    rw [div_pow, one_pow, Real.sq_sqrt hCT.le] at h1
    exact h1
  have hprod : C * T * ‖critical n c‖ ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsq hCT.le
    rwa [mul_one_div_cancel hCT.ne'] at this
  exact ⟨m, T, canonicalBudget_spec c m, hprod, by linarith, hn hcr0 hd hsh⟩

/-- Zero-area criterion for fixed-shift proximity drops. -/
public theorem infiniteReturns_fixed_shift_proximity_drop_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧
      ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → ∃ r : ℝ, 0 < r ∧
        ∀ᶠ n in atTop, ‖critical n c‖ < r → ‖dyn c (n + 1)‖ ≤ A → Shielded c n B →
          (1 + δ) * proximity c (n + 1 + m) ≤ proximity c (n - 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, δ, m, hδ, h⟩
  exact ⟨hinf, ample_of_fixed_shift_proximity_drop hinf hδ h⟩

/-- Uniform finite-horizon proximity rigidity on every non-ample `InfiniteReturns` parameter:
there is a universal `A ≥ 1` such that for every `δ > 0`, there exists `B ≥ 1` such that
for every non-ample `InfiniteReturns` parameter `c`, every finite horizon `M`, and every `r > 0`,
infinitely many deep bounded-multiplier shielded returns `n` satisfy
`proximity c (n - 1) < (1 + δ) * proximity c (n + 1 + m)` for ALL `m ≤ M` simultaneously. -/
public theorem nonAmple_finite_horizon_proximity_obstruction :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 1 ≤ B ∧
      ∀ c : ℂ, InfiniteReturns c → ¬ Ample c → ∀ (M : ℕ) (r : ℝ), 0 < r →
        ∃ᶠ n in atTop, ‖critical n c‖ < r ∧ ‖dyn c (n + 1)‖ ≤ A ∧ Shielded c n B ∧
          ∀ m ≤ M, proximity c (n - 1) < (1 + δ) * proximity c (n + 1 + m) := by
  obtain ⟨A, hA, hsamples⟩ := Signed.samples
  refine ⟨A, hA, fun δ hδ ↦ ?_⟩
  obtain ⟨B, C, hB, hC, hU⟩ := hsamples δ hδ
  refine ⟨B, hB, fun c hinf hna M r hr ↦ ?_⟩
  let T := canonicalBudget c M
  have hT : 0 < T := canonicalBudget_pos c M
  have hCT : 0 < C * T := mul_pos (lt_of_lt_of_le one_pos hC) hT
  let K : ℝ := 1 + (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    fun m ↦ ‖dyn c (m + 1)‖
  have hK : 0 < K := by
    have h0 : 0 ≤ (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        fun m ↦ ‖dyn c (m + 1)‖ :=
      le_trans (norm_nonneg _) (Finset.le_sup' (f := fun m ↦ ‖dyn c (m + 1)‖)
        (Finset.mem_range.mpr (Nat.succ_pos M)))
    linarith
  let r' := min r (1 / Real.sqrt (C * T))
  have hr' : 0 < r' := lt_min hr (by positivity)
  refine (hU c hinf hna K r' hK hr').mono fun n ⟨hcr', hd, hsh, hprox⟩ ↦ ?_
  have hcr : ‖critical n c‖ < r := lt_of_lt_of_le hcr' (min_le_left _ _)
  have hcr1 : ‖critical n c‖ ≤ 1 / Real.sqrt (C * T) :=
    (lt_of_lt_of_le hcr' (min_le_right _ _)).le
  have hsq : ‖critical n c‖ ^ 2 ≤ 1 / (C * T) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hcr1 2
    rw [div_pow, one_pow, Real.sq_sqrt hCT.le] at h1
    exact h1
  have hprod : C * T * ‖critical n c‖ ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsq hCT.le
    rwa [mul_one_div_cancel hCT.ne'] at this
  refine ⟨hcr, hd, hsh, fun m hm ↦ ?_⟩
  have hbud : Budget c m T := (canonicalBudget_spec c M).prior hm
  have hdm : ‖dyn c (m + 1)‖ ≤ K := by
    have hsup : ‖dyn c (m + 1)‖ ≤
        (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
          fun j ↦ ‖dyn c (j + 1)‖ :=
      Finset.le_sup' (f := fun j ↦ ‖dyn c (j + 1)‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    linarith
  exact hprox hbud hprod hdm

/-- Every `InfiniteReturns` parameter without `PersistentPairs` has zero planar area. -/
public theorem infiniteReturns_no_persistentPairs_null :
    volume {c : ℂ | InfiniteReturns c ∧ ¬ PersistentPairs c} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, hnp⟩
  exact ⟨hinf, coverage_of_no_pairs hinf hnp⟩

/-- Zero-area criterion for guided returns with positive parameter gain. -/
public theorem infiniteReturns_guided_gain_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ η δ : ℝ, 0 < η ∧ η < 1 ∧ 0 < δ ∧
      ∃ᶠ k in atTop, ∃ n L, Guided c n k L η ∧ δ ≤ Contacts.gain c k} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, η, δ, hη0, hη1, hδ, hfreq⟩
  exact ⟨hinf, PhaseFlat.coverage hinf hη0 hη1 hδ hfreq⟩

/-- Zero-area criterion for `Scaled` bounded-multiplier returns with positive gain. -/
public theorem infiniteReturns_scaled_gain_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ A B ε : ℝ, 1 ≤ A ∧ 0 < B ∧ 0 < ε ∧
      ∀ K : ℝ, 1 ≤ K → ∃ᶠ n in atTop,
        ‖dyn c (n + 1)‖ ≤ B ∧ Local.Scaled c (n + 1) A K ∧ ε ≤ Contacts.gain c n} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, B, ε, hA, hB, hε, h⟩
  exact ⟨hinf, Local.coverage hinf.exceptional_mem hA hB hε h⟩

/-- Pure critical-orbit distance and derivative-comparison zero-area criterion at
positive-gain returns. -/
public theorem infiniteReturns_relative_record_gain_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ A ε R : ℝ, 1 ≤ A ∧ 0 < ε ∧ 0 < R ∧
      ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
        ‖dyn c (n + 1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n ∧
        ∀ i < n + 1, dist (critical i c) (critical (n + 1) c) ≤ R * ‖critical n c‖ ^ 2 →
          ‖dyn c (n + 1)‖ ≤ A * ‖dyn c i‖} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, ε, R, hA, hε, hR, h⟩
  exact ⟨hinf, Local.relative_coverage hinf.exceptional_mem hA hε hR h⟩

/-- Zero-area criterion for unnested shielded bounded-multiplier positive-gain returns. -/
public theorem infiniteReturns_unnested_shielded_gain_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ (A ε B T : ℝ) (m : ℕ),
      0 < A ∧ 0 < ε ∧ 1 ≤ T ∧
      ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ ε ≤ Contacts.gain c n ∧
        Shielded c n B ∧ ¬ Nested c n m T} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, ε, B, T, m, hA, hε, hT, hfreq⟩
  exact ⟨hinf, nested_coverage hinf.exceptional_mem hA hε hT hfreq⟩

/-- Zero-area criterion for unnested guided positive-gain returns. -/
public theorem infiniteReturns_unnested_guided_gain_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ (ε T η : ℝ) (m : ℕ),
      0 < ε ∧ 1 ≤ T ∧ 0 < η ∧ η < 1 ∧
      ∃ᶠ k in atTop, ε ≤ Contacts.gain c k ∧
        (∃ n L, Guided c n k L η) ∧ ¬ Nested c k m T} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, ε, T, η, m, hε, hT, hη0, hη1, hfreq⟩
  exact ⟨hinf, guided_coverage hinf hε hT hη0 hη1 hfreq⟩

/-- Zero-area criterion for isolated `Leap` returns with either small derivative
(`64 * ‖dyn c (q + 1)‖ ≤ 1`) or bounded derivative and positive parameter gain. -/
public theorem infiniteReturns_leap_small_deriv_or_gain_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧
      ∀ B : ℝ, 1 ≤ B → ∃ᶠ q in atTop, Leap c q B ∧
        (64 * ‖dyn c (q + 1)‖ ≤ 1 ∨ (‖dyn c (q + 1)‖ ≤ A ∧ ε ≤ Contacts.gain c q))} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, ε, hA, hε, h⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨B, hB, hev⟩ := isolated_gain hinf.exceptional_mem hna hε hA
  obtain ⟨q, ⟨hleap, hcase⟩, hobs⟩ := ((h B hB).and_eventually hev).exists
  obtain ⟨hgt, hgain⟩ := hobs hleap
  rcases hcase with hsmall | ⟨hbd, hge⟩
  · linarith
  · exact hge.not_gt (hgain hbd)

/-- Master exact equivalence strengthening
`infiniteReturns_null_iff_typical_synchronized_signed_obstruction` with
`PersistentPairs`, uniform `Slow ∧ Both` pairs, uniform finite-horizon
signed-rescaling proximity rigidity, guided-return quietness, nested-return
obstructions, and leap-gain obstructions. -/
public theorem infiniteReturns_null_iff_signed_rescaling_obstruction :
    ∃ (A_sync A_pair B_pair A_res : ℝ),
      0 < A_sync ∧ 0 < A_pair ∧ 1 ≤ B_pair ∧ 1 ≤ A_res ∧
      (volume {c : ℂ | InfiniteReturns c} = 0 ↔
        volume {c : ℂ | InfiniteReturns c ∧ c ∈ coreExceptional ∧
          ThickAt exceptional c ∧ Subexponential c ∧
          (∀ m : ℕ, Summable (fun U : ↑components ↦
            (1 + CenterPotential.reach c U) ^ (-((2 : ℝ) + ((m : ℝ) + 1)⁻¹)))) ∧
          Ramified.Landing.Synchronized c A_sync ∧
          PersistentPairs c ∧
          (∀ (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
            ∃ n z, 0 < n ∧ ‖z‖ < δ ∧ Slow c z n A_pair B_pair ∧ Both c z n N ε) ∧
          (∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 1 ≤ B ∧ ∀ (M : ℕ) (r : ℝ), 0 < r →
            ∃ᶠ n in atTop, ‖critical n c‖ < r ∧ ‖dyn c (n + 1)‖ ≤ A_res ∧ Shielded c n B ∧
              ∀ m ≤ M, proximity c (n - 1) < (1 + δ) * proximity c (n + 1 + m)) ∧
          (∀ η δ : ℝ, 0 < η → η < 1 → 0 < δ →
            ∀ᶠ k in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η → Contacts.gain c k < δ) ∧
          (∀ (A ε B T : ℝ) (m : ℕ), 0 < A → 0 < ε → 1 ≤ T →
            ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → ε ≤ Contacts.gain c n →
              Shielded c n B → Nested c n m T) ∧
          (∀ A ε : ℝ, 0 < A → 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
            ∀ᶠ q in atTop, Leap c q B → 1 < 64 * ‖dyn c (q + 1)‖ ∧
              (‖dyn c (q + 1)‖ ≤ A → Contacts.gain c q < ε)) ∧
          (∀ᶠ n in atTop, ¬ ReturnJet.Reciprocal.Translation.GoodReturn c n)} = 0) := by
  obtain ⟨A_sync, hAs, hiff⟩ := infiniteReturns_null_iff_typical_synchronized_signed_obstruction
  obtain ⟨A_pair, B_pair, hAp, hBp, hpairs⟩ := uniform_pairs
  obtain ⟨A_res, hAr, hres⟩ := nonAmple_finite_horizon_proximity_obstruction
  refine ⟨A_sync, A_pair, B_pair, A_res, hAs, hAp, hBp, hAr, ?_⟩
  rw [hiff]
  constructor
  · intro h0
    refine measure_mono_null ?_ h0
    rintro c ⟨hinf, hcore, hth, hsub, hpot, hsync, _, _, _, _, _, _, _⟩
    have hna : ¬ Ample c := hcore.2.2.2.2.2.2
    obtain ⟨β, hβ, hpow⟩ := power_divergence
    exact ⟨hinf, hcore, hth, hsub, hpot, hsync,
      (divergence hinf).1, ⟨β, hβ, hpow c hinf⟩,
      nonAmple_good_return_obstruction hna,
      fun L hL ↦ nonAmple_prefix_gap_obstruction hinf hna hL,
      fun L hL ↦ nonAmple_prefix_clearance_obstruction hinf hna hL,
      fun L hL ↦ Pushforward.Rings.obstruction hinf hL hna⟩
  · intro h0
    refine measure_mono_null ?_ h0
    rintro c ⟨hinf, hcore, hth, hsub, hpot, hsync, _, _, hng, _, _, _⟩
    have hna : ¬ Ample c := hcore.2.2.2.2.2.2
    refine ⟨hinf, hcore, hth, hsub, hpot, hsync, pairs hinf hna,
      fun N ε δ hε hδ ↦ hpairs c hinf hna N ε δ hε hδ,
      fun δ hδ ↦ ?_,
      fun η δ hη0 hη1 hδ ↦ PhaseFlat.quiet hinf hna hη0 hη1 hδ,
      fun A ε B T m hA hε hT ↦ nested hinf.exceptional_mem hna hA hε B m hT,
      fun A ε hA hε ↦ isolated_gain hinf.exceptional_mem hna hε hA,
      hng⟩
    obtain ⟨B, hB, hU⟩ := hres δ hδ
    exact ⟨B, hB, fun M r hr ↦ hU c hinf hna M r hr⟩

end
end MandelbrotArea.Periods
