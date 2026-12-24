module

public import MandelbrotArea.QuadTransferLowGainClashBridge
public import MandelbrotArea.DerivativeCoverage
public import MandelbrotArea.ReciprocalCoverage
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The `inf_m ‖dyn c m‖` Dichotomy on `InfiniteReturns c ∧ ¬Ample c` (Pass 44)

This module resolves the two complementary regimes of `inf_m ‖dyn c m‖` on
`InfiniteReturns c ∧ ¬Ample c` and bridges `DerivativeCoverage` and `ReciprocalCoverage`:

1. **Half A (`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`):**
   - `low_critical_lower_of_dyn_lower`: unconditionally, at every `Low c C n` scale (`C ≥ 1`),
     `η / (2 * C) ≤ ‖critical n c‖` (via `dyn c (n + 1) = 2 * critical n c * dyn c n` and
     `Low.bounded`).
2. **Half B (`∀ η > 0, ∃ m, ‖dyn c m‖ < η`):**
   - `low_dyn_tendsto_zero_of_inf_dyn_zero`: unconditionally, `‖dyn c (n + 1)‖ → 0` along
     `Low c C (n + 1)`.
   - `low_barrier_total_unbounded_of_inf_dyn_zero_of_not_ample`: on `c ∉ attracting ∧ ¬Ample c`
     with `inf_m ‖dyn c m‖ = 0`, `Surgery.Barrier.total c (n + 1) B → +∞` along `Low c C (n + 1)`.
   - `infiniteReturns_inf_dyn_zero_bounded_barrier_total_null`: planar zero-area criterion.
3. **Complete Dichotomy & Coverage Criteria:**
   - `infiniteReturns_not_ample_inf_dyn_dichotomy`: exhaustive split of `InfiniteReturns c ∧ ¬Ample c`
     into Half A vs Half B (simultaneously forcing `‖dyn c (n + 1)‖ < ε`, `Contacts.gain c n < ε`,
     and `M < Surgery.Barrier.total c (n + 1) B` along `Low c C (n + 1)`).
   - `infiniteReturns_derivative_isolated_null` (`DerivativeCoverage`).
   - `infiniteReturns_reciprocal_check_null` (`ReciprocalCoverage`).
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

/-! ### 1. Half A: Uniformly Bounded-Below Derivative -/

/-- Unconditional Half-A bound: if `η ≤ ‖dyn c m‖` for all `m`, then at every `Low c C n`
scale (`C ≥ 1`), `η / (2 * C) ≤ ‖critical n c‖`. -/
public theorem low_critical_lower_of_dyn_lower
    {c : ℂ} {η C : ℝ} {n : ℕ} (hC : 1 ≤ C)
    (hlow_dyn : ∀ m : ℕ, η ≤ ‖dyn c m‖) (hLow : Low c C n) :
    η / (2 * C) ≤ ‖critical n c‖ := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hstep : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_two]
  have hbd : ‖dyn c n‖ ≤ C := hLow.bounded
  have hη : η ≤ 2 * ‖critical n c‖ * C := by
    calc η ≤ ‖dyn c (n + 1)‖ := hlow_dyn (n + 1)
      _ = 2 * ‖critical n c‖ * ‖dyn c n‖ := hstep
      _ ≤ 2 * ‖critical n c‖ * C := by gcongr
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C)]
  linarith

/-! ### 2. Half B: `inf_m ‖dyn c m‖ = 0` Forces `‖dyn‖ → 0`, `gain → 0`, and `Barrier.total → +∞` -/

/-- Unconditional Half-B bound: if `∀ η > 0, ∃ m, ‖dyn c m‖ < η`, then for every `C ≥ 1` and
`ε > 0`, eventually `Low c C (n + 1) → ‖dyn c (n + 1)‖ < ε`. -/
public theorem low_dyn_tendsto_zero_of_inf_dyn_zero
    {c : ℂ} {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε)
    (hinf0 : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) → ‖dyn c (n + 1)‖ < ε := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨m, hm⟩ := hinf0 (ε / C) (div_pos hε hCpos)
  filter_upwards [eventually_ge_atTop m] with n hnm hLow
  have h1 : ‖dyn c (n + 1)‖ ≤ C * ‖dyn c m‖ := hLow m (by omega)
  have h2 : C * ‖dyn c m‖ < ε := (lt_div_iff₀' hCpos).mp hm
  linarith

/-- On `InfiniteReturns c ∧ ¬Ample c` with `inf_m ‖dyn c m‖ = 0`, for every `C ≥ 1`, `B > 0`,
and `M : ℝ`, eventually `Low c C (n + 1) → M < Surgery.Barrier.total c (n + 1) B`. -/
public theorem low_barrier_total_unbounded_of_inf_dyn_zero_of_not_ample
    {c : ℂ} {C B M : ℝ} (hinf : InfiniteReturns c) (hnotA : ¬Ample c)
    (hC : 1 ≤ C) (hB : 0 < B)
    (hinf0 : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) → M < Surgery.Barrier.total c (n + 1) B := by
  have hBar := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Barrier.obstruction hinf.exceptional_mem.2 hnotA zero_lt_one hB)
  let ε : ℝ := min B (B * Real.exp (-(2 * |M| + 1)))
  have hε : 0 < ε := lt_min hB (mul_pos hB (Real.exp_pos _))
  filter_upwards [hBar, low_dyn_tendsto_zero_of_inf_dyn_zero hC hε hinf0] with n hB_n hD_n hLow
  have hltε : ‖dyn c (n + 1)‖ < ε := hD_n hLow
  have hltB : ‖dyn c (n + 1)‖ < B := lt_of_lt_of_le hltε (min_le_left _ _)
  have hpos : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr (hinf.nonzero (n + 1))
  have hObs : Real.log (B / ‖dyn c (n + 1)‖) ≤ 2 * Surgery.Barrier.total c (n + 1) B := by
    simpa only [one_mul] using hB_n hltB
  have hltExp : ‖dyn c (n + 1)‖ < B * Real.exp (-(2 * |M| + 1)) :=
    lt_of_lt_of_le hltε (min_le_right _ _)
  have hratio : Real.exp (2 * |M| + 1) < B / ‖dyn c (n + 1)‖ := by
    rw [lt_div_iff₀ hpos]
    have h1 : Real.exp (2 * |M| + 1) * ‖dyn c (n + 1)‖ <
        Real.exp (2 * |M| + 1) * (B * Real.exp (-(2 * |M| + 1))) :=
      mul_lt_mul_of_pos_left hltExp (Real.exp_pos _)
    have h2 : Real.exp (2 * |M| + 1) * (B * Real.exp (-(2 * |M| + 1))) = B := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hlog : 2 * |M| + 1 < Real.log (B / ‖dyn c (n + 1)‖) := by
    have h := Real.log_lt_log (Real.exp_pos _) hratio
    rwa [Real.log_exp] at h
  have hMle : M ≤ |M| := le_abs_self M
  linarith

/-- Planar zero-area criterion for `InfiniteReturns c` with `inf_m ‖dyn c m‖ = 0` having
bounded `Surgery.Barrier.total c (n + 1) B ≤ M` at infinitely many `Low c C (n + 1)` scales. -/
public theorem infiniteReturns_inf_dyn_zero_bounded_barrier_total_null
    {C B M : ℝ} (hC : 1 ≤ C) (hB : 0 < B) :
    volume {c : ℂ | InfiniteReturns c ∧
      (∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧ Surgery.Barrier.total c (n + 1) B ≤ M} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  have hEv :=
    low_barrier_total_unbounded_of_inf_dyn_zero_of_not_ample hc.1 hna hC hB hc.2.1 (M := M)
  obtain ⟨n, ⟨hLow, hle⟩, hN⟩ := (hc.2.2.and_eventually hEv).exists
  exact hle.not_gt (hN hLow)

/-! ### 3. Complete `inf_m ‖dyn c m‖` Dichotomy & Coverage Criteria -/

/-- Complete, exhaustive `inf_m ‖dyn c m‖` dichotomy on `InfiniteReturns c ∧ ¬Ample c`:
either (Half A) `‖dyn c m‖` is uniformly bounded below by `η > 0` and `η / (2 * C) ≤ ‖critical n c‖`
at every `Low c C n` scale, or (Half B) along `Low c C (n + 1)` we simultaneously have
`‖dyn c (n + 1)‖ → 0`, `Contacts.gain c n → 0`, and `Surgery.Barrier.total c (n + 1) B → +∞`. -/
public theorem infiniteReturns_not_ample_inf_dyn_dichotomy
    {c : ℂ} (hinf : InfiniteReturns c) (hnotA : ¬Ample c) :
    (∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
      ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, Low c C n → η / (2 * C) ≤ ‖critical n c‖) ∨
    (∀ C ε B M : ℝ, 1 ≤ C → 0 < ε → 0 < B →
      ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
        ‖dyn c (n + 1)‖ < ε ∧ Contacts.gain c n < ε ∧
          M < Surgery.Barrier.total c (n + 1) B) := by
  by_cases hinf0 : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η
  · refine Or.inr fun C ε B M hC hε hB ↦ ?_
    filter_upwards
      [low_dyn_tendsto_zero_of_inf_dyn_zero hC hε hinf0,
       low_implies_gain_small_of_inf_dyn_zero_of_not_ample hinf.exceptional_mem hnotA hC hε hinf0,
       low_barrier_total_unbounded_of_inf_dyn_zero_of_not_ample hinf hnotA hC hB hinf0 (M := M)]
      with n hD hG hBar hLow
    exact ⟨hD hLow, hG hLow, hBar hLow⟩
  · push Not at hinf0
    obtain ⟨η, hη, hge⟩ := hinf0
    exact Or.inl ⟨η, hη, hge, fun C hC n hLow ↦ low_critical_lower_of_dyn_lower hC hge hLow⟩

/-- Planar zero-area criterion from `DerivativeCoverage` (`Sublevel.coverage`). -/
public theorem infiniteReturns_derivative_isolated_null
    {A : ℝ} (hA : 0 < A) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ Sublevel.isolated c n (32 * A)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1, Sublevel.coverage hA hc.2⟩

/-- Planar zero-area criterion from `ReciprocalCoverage` (`ReturnJet.Reciprocal.coverage`). -/
public theorem infiniteReturns_reciprocal_check_null
    {L : ℝ} (hL : 0 < L) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L ∧ ReturnJet.Reciprocal.Check c n} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1, ReturnJet.Reciprocal.coverage hc.1 hL hc.2⟩

end
end MandelbrotArea.Periods
