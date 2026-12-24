module

public import MandelbrotArea.QuadTransferLyapunovNull
public import MandelbrotArea.QuadBandBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulative Return-Weight Explosion, Geometric Contraction, and Dynamic-Depth Zero-Area Criteria

We bridge the density-1 complement `{n | ¬ GoodScale c K L C n}` of `QuadTransferDensityNull` and
`QuadTransferLyapunovNull` through the exact algebraic factorization

  `Weight.energy c n = ‖critical n c‖ ^ 2 * cumWeight c n`,

where `cumWeight c n := ∑ i ∈ Finset.range n, (‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖)⁻¹`.

This yields four new results:

1. **Multiplicative growth of `cumWeight`**: at every `(K, C)`-low-energy scale `n`
   (`critical n c ≠ 0`, `0 < ‖dyn c (n + 1)‖ ≤ K`, `C * Weight.energy c n ≤ 1`),
   `cumWeight c (n + 1) ≥ (1 + C / K) * cumWeight c n`, with no `Subexponential` or `Contacts.Deep`
   hypothesis.

2. **Geometric contraction & unconditional finiteness / zero density**: between any two
   `(K, C)`-low-energy scales `m < n`, `‖critical n c‖ ^ 2 ≤ (K / C) * ‖critical m c‖ ^ 2`.
   For every `c ∈ M` and `C > 2 * K`:
   - If `‖dyn c n‖ ≤ B` is uniformly bounded, `{n | Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1}`
     is **finite** (sharpening `QuadTransferLyapunovNull`'s `o(N / log N)` bound to `O(1)` and
     removing both `Subexponential c` and `Contacts.Deep`), so eventually every
     `DeepBoundedScale c K L n` for `c ∈ M \ attracting` is an `EnergyExplosion`.
   - If `SubexponentialDyn c` holds (zero upper Lyapunov exponent),
     `{n | Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1}` has **exact natural density `0`**,
     again without `Subexponential c` or `Contacts.Deep`.

3. **Density-1 energy-explosion dichotomy & forced earlier small-weight witnesses**: for every
   `Subexponential` parameter `c ∈ M \ attracting`, the gap between `DeepBoundedScale` and
   `EnergyExplosion` counts is eventually `< α * N`, and every `EnergyExplosion` at scale `n`
   forces an earlier return `i < n` with
   `‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖ < C * n * ‖critical n c‖ ^ 2` and
   `‖dyn c (i + 1)‖ < (C / L ^ 2) * n`.

4. **Dynamic-depth (non-summable) zero-area criteria**: generalizing `QuadTransferLyapunovNull`'s
   Nowicki–van Strien summability bridge to arbitrary non-summable reciprocal multipliers,
   including unconditional planar measure zero for `InfiniteReturns` parameters with bounded-below
   multipliers `c₀ ≤ ‖dyn c (i + 1)‖` and positive upper density of `√n`-deep bounded-model returns.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real BigOperators Classical

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands

/-- Cumulative critical-return weight up to time `n`:
`Weight.energy c n = ‖critical n c‖ ^ 2 * cumWeight c n`. -/
@[expose] public def cumWeight (c : ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖)⁻¹

/-- A scale `n` where `critical n c ≠ 0`, `0 < ‖dyn c (n + 1)‖ ≤ K`, and
`C * Weight.energy c n ≤ 1`, requiring neither `Contacts.Deep` nor `Subexponential`. -/
@[expose] public def LowEnergyScale (c : ℂ) (K C : ℝ) (n : ℕ) : Prop :=
  critical n c ≠ 0 ∧ 0 < ‖dyn c (n + 1)‖ ∧ ‖dyn c (n + 1)‖ ≤ K ∧ C * Weight.energy c n ≤ 1

/-- A `DeepBoundedScale` whose `Weight.energy` exceeds `1 / C`. -/
@[expose] public def EnergyExplosion (c : ℂ) (K L C : ℝ) (n : ℕ) : Prop :=
  DeepBoundedScale c K L n ∧ 1 < C * Weight.energy c n

/-! ### 1. Cumulative weight factorization and multiplicative growth -/

public lemma cumWeight_nonneg (c : ℂ) (n : ℕ) : 0 ≤ cumWeight c n := by
  unfold cumWeight
  exact Finset.sum_nonneg fun i _ ↦ by positivity

public lemma cumWeight_mono (c : ℂ) {m n : ℕ} (hmn : m ≤ n) :
    cumWeight c m ≤ cumWeight c n := by
  unfold cumWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun i _ _ ↦ by positivity

public lemma weight_energy_eq_sq_mul_cumWeight (c : ℂ) (n : ℕ) :
    Weight.energy c n = ‖critical n c‖ ^ 2 * cumWeight c n := by
  unfold Weight.energy Weight.term cumWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow, div_div, div_eq_mul_inv]

public lemma cumWeight_one (c : ℂ) : cumWeight c 1 = (2 * ‖c‖ ^ 3)⁻¹ := by
  unfold cumWeight
  simp only [Finset.sum_range_one, dyn_succ, dyn_zero, norm_mul, Complex.norm_two, norm_one]
  change (‖c‖ ^ 2 * (2 * ‖c‖ * 1))⁻¹ = (2 * ‖c‖ ^ 3)⁻¹
  congr 1
  ring

public lemma cumWeight_succ_ge_of_lowEnergy {c : ℂ} {K C : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (h : LowEnergyScale c K C n) :
    (1 + C / K) * cumWeight c n ≤ cumWeight c (n + 1) := by
  rcases h with ⟨hnz, hdyn_pos, hdyn_le, he⟩
  have hcrit_pos : 0 < ‖critical n c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnz)
  have hden_pos : 0 < ‖critical n c‖ ^ 2 * ‖dyn c (n + 1)‖ := mul_pos hcrit_pos hdyn_pos
  have he' : C * (‖critical n c‖ ^ 2 * cumWeight c n) ≤ 1 := by
    rwa [← weight_energy_eq_sq_mul_cumWeight]
  have hstep1 : (C / ‖dyn c (n + 1)‖) * cumWeight c n ≤
      (‖critical n c‖ ^ 2 * ‖dyn c (n + 1)‖)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hden_pos]
    have hdiv : (C / ‖dyn c (n + 1)‖) * cumWeight c n * (‖critical n c‖ ^ 2 * ‖dyn c (n + 1)‖) =
        C * (‖critical n c‖ ^ 2 * cumWeight c n) := by
      field_simp [hdyn_pos.ne']
    linarith
  have hdiv_le : C / K ≤ C / ‖dyn c (n + 1)‖ :=
    div_le_div_of_nonneg_left hC hdyn_pos hdyn_le
  have hstep2 : (C / K) * cumWeight c n ≤ (‖critical n c‖ ^ 2 * ‖dyn c (n + 1)‖)⁻¹ :=
    (mul_le_mul_of_nonneg_right hdiv_le (cumWeight_nonneg c n)).trans hstep1
  have hsucc : cumWeight c (n + 1) =
      cumWeight c n + (‖critical n c‖ ^ 2 * ‖dyn c (n + 1)‖)⁻¹ := by
    unfold cumWeight
    exact Finset.sum_range_succ _ n
  rw [hsucc, add_mul, one_mul]
  linarith

public lemma cumWeight_ge_pow_mul_of_lowEnergy_finset {c : ℂ} {K C : ℝ} {N : ℕ}
    (hK : 0 < K) (hC : 0 ≤ C) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 N) (hS : ∀ n ∈ S, LowEnergyScale c K C n) :
    (1 + C / K) ^ S.card * cumWeight c 1 ≤ cumWeight c (N + 1) := by
  let f : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have hbase : ∀ k (hk : k ≤ S.card),
      (1 + C / K) ^ k * cumWeight c 1 ≤
        if h0 : k = 0 then cumWeight c 1 else cumWeight c (f ⟨k - 1, by omega⟩ + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      have hfk_mem : f ⟨k, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨k, by omega⟩
      have hfk_Icc : f ⟨k, by omega⟩ ∈ Finset.Icc 1 N := hsub hfk_mem
      have hfk_ge1 : 1 ≤ f ⟨k, by omega⟩ := (Finset.mem_Icc.mp hfk_Icc).1
      have hstep := cumWeight_succ_ge_of_lowEnergy hC (hS _ hfk_mem)
      by_cases hk0 : k = 0
      · subst hk0
        have hmono : cumWeight c 1 ≤ cumWeight c (f ⟨0, by omega⟩) := cumWeight_mono c hfk_ge1
        calc (1 + C / K) ^ 1 * cumWeight c 1
            = (1 + C / K) * cumWeight c 1 := by ring
          _ ≤ (1 + C / K) * cumWeight c (f ⟨0, by omega⟩) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
          _ ≤ cumWeight c (f ⟨0, by omega⟩ + 1) := hstep
      · have ih' := ih (by omega)
        simp only [hk0, ↓reduceDIte] at ih'
        have hlt : f ⟨k - 1, by omega⟩ < f ⟨k, by omega⟩ :=
          f.strictMono (by simp [Fin.lt_def]; omega)
        have hmono : cumWeight c (f ⟨k - 1, by omega⟩ + 1) ≤ cumWeight c (f ⟨k, by omega⟩) :=
          cumWeight_mono c (Nat.succ_le_of_lt hlt)
        calc (1 + C / K) ^ (k + 1) * cumWeight c 1
            = (1 + C / K) * ((1 + C / K) ^ k * cumWeight c 1) := by ring
          _ ≤ (1 + C / K) * cumWeight c (f ⟨k - 1, by omega⟩ + 1) :=
              mul_le_mul_of_nonneg_left ih' (by positivity)
          _ ≤ (1 + C / K) * cumWeight c (f ⟨k, by omega⟩) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
          _ ≤ cumWeight c (f ⟨k, by omega⟩ + 1) := hstep
  have hfull := hbase S.card le_rfl
  by_cases h0 : S.card = 0
  · simp only [h0, ↓reduceDIte] at hfull
    rw [h0, pow_zero, one_mul]
    exact cumWeight_mono c (Nat.le_add_left 1 N)
  · simp only [h0, ↓reduceDIte] at hfull
    have hlast_mem : f ⟨S.card - 1, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨S.card - 1, by omega⟩
    have hlast_le : f ⟨S.card - 1, by omega⟩ ≤ N := (Finset.mem_Icc.mp (hsub hlast_mem)).2
    exact hfull.trans (cumWeight_mono c (Nat.add_le_add_right hlast_le 1))

/-! ### 2. Geometric critical-return contraction, finiteness, and zero density -/

public lemma lowEnergyScale_of_scale {c : ℂ} {K C : ℝ} {n : ℕ}
    (hs : Scale c n ‖critical n c‖ K) (he : C * Weight.energy c n ≤ 1) :
    LowEnergyScale c (2 * K) C n := by
  have hKpos : 0 < K := hs.pos
  have hmodel_pos : 0 < ‖model n c‖ := by
    by_contra h
    push Not at h
    have h0 : ‖model n c‖ = 0 := le_antisymm h (norm_nonneg _)
    have hlo := hs.lower
    rw [h0, mul_zero] at hlo
    linarith
  have hdyn_eq : ‖dyn c (n + 1)‖ = 2 * ‖model n c‖ := by
    rw [dyn_succ, show (2 : ℂ) * critical n c * dyn c n = 2 * model n c by rw [model]; ring,
      norm_mul, Complex.norm_two]
  refine ⟨hs.nz, ?_, ?_, he⟩
  · rw [hdyn_eq]; positivity
  · rw [hdyn_eq]; linarith [hs.upper]

public lemma norm_critical_sq_step_of_lowEnergy {c : ℂ} {K C : ℝ} {m n : ℕ}
    (hmn : m < n) (hC : 0 < C)
    (hm : LowEnergyScale c K C m) (hn : C * Weight.energy c n ≤ 1) :
    ‖critical n c‖ ^ 2 ≤ (K / C) * ‖critical m c‖ ^ 2 := by
  rcases hm with ⟨hm_nz, hdyn_pos, hdyn_le, _⟩
  have hKpos : 0 < K := lt_of_lt_of_le hdyn_pos hdyn_le
  have hm_pos : 0 < ‖critical m c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm_nz)
  have hterm_le : Weight.term c n m ≤ Weight.energy c n := by
    unfold Weight.energy
    exact Finset.single_le_sum (f := fun i ↦ Weight.term c n i)
      (fun i _ ↦ by unfold Weight.term; positivity) (Finset.mem_range.mpr hmn)
  have hCterm : C * Weight.term c n m ≤ 1 :=
    (mul_le_mul_of_nonneg_left hterm_le hC.le).trans hn
  have hterm_ge : ‖critical n c‖ ^ 2 / (‖critical m c‖ ^ 2 * K) ≤ Weight.term c n m := by
    unfold Weight.term
    rw [div_pow, div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hm_pos hdyn_pos)
      (mul_le_mul_of_nonneg_left hdyn_le hm_pos.le)
  have hbound : C * (‖critical n c‖ ^ 2 / (‖critical m c‖ ^ 2 * K)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hterm_ge hC.le).trans hCterm
  have hden_pos : 0 < ‖critical m c‖ ^ 2 * K := mul_pos hm_pos hKpos
  rw [← mul_div_assoc, div_le_iff₀ hden_pos] at hbound
  have hfinal : C * ‖critical n c‖ ^ 2 ≤ K * ‖critical m c‖ ^ 2 := by linarith
  rw [show (K / C) * ‖critical m c‖ ^ 2 = (K * ‖critical m c‖ ^ 2) / C by ring,
    le_div_iff₀ hC]
  linarith

public lemma norm_critical_sq_le_pow_of_lowEnergy_finset {c : ℂ} {K C : ℝ}
    (hK : 0 < K) (hC : 0 < C) {S : Finset ℕ} (hne : S.Nonempty)
    (hS : ∀ n ∈ S, LowEnergyScale c K C n) :
    ‖critical (S.max' hne) c‖ ^ 2 ≤ (K / C) ^ (S.card - 1) * ‖critical (S.min' hne) c‖ ^ 2 := by
  let f : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  have hmin : f ⟨0, hpos⟩ = S.min' hne := by
    apply le_antisymm
    · exact le_of_not_gt fun hlt ↦ by
        have hmem : S.min' hne ∈ Set.range f := by
          rw [S.range_orderEmbOfFin rfl]
          exact Finset.min'_mem S hne
        obtain ⟨j, hj⟩ := hmem
        have hle : f ⟨0, hpos⟩ ≤ f j := f.monotone (show (⟨0, hpos⟩ : Fin S.card) ≤ j from Nat.zero_le j.1)
        rw [hj] at hle
        exact hlt.not_ge hle
    · exact Finset.min'_le S _ (S.orderEmbOfFin_mem rfl ⟨0, hpos⟩)
  have hmax : f ⟨S.card - 1, by omega⟩ = S.max' hne := by
    apply le_antisymm
    · exact Finset.le_max' S _ (S.orderEmbOfFin_mem rfl ⟨S.card - 1, by omega⟩)
    · exact le_of_not_gt fun hlt ↦ by
        have hmem : S.max' hne ∈ Set.range f := by
          rw [S.range_orderEmbOfFin rfl]
          exact Finset.max'_mem S hne
        obtain ⟨j, hj⟩ := hmem
        have hle : f j ≤ f ⟨S.card - 1, by omega⟩ :=
          f.monotone (show j ≤ ⟨S.card - 1, by omega⟩ from Nat.le_sub_one_of_lt j.isLt)
        rw [hj] at hle
        exact hlt.not_ge hle
  have hind : ∀ j (hj : j < S.card),
      ‖critical (f ⟨j, hj⟩) c‖ ^ 2 ≤ (K / C) ^ j * ‖critical (f ⟨0, hpos⟩) c‖ ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hj' : j < S.card := by omega
      have hlt : f ⟨j, hj'⟩ < f ⟨j + 1, hj⟩ := f.strictMono (by simp [Fin.lt_def])
      have hmj := hS _ (S.orderEmbOfFin_mem rfl ⟨j, hj'⟩)
      have hmj1 := hS _ (S.orderEmbOfFin_mem rfl ⟨j + 1, hj⟩)
      have hstep := norm_critical_sq_step_of_lowEnergy hlt hC hmj hmj1.2.2.2
      calc ‖critical (f ⟨j + 1, hj⟩) c‖ ^ 2
          ≤ (K / C) * ‖critical (f ⟨j, hj'⟩) c‖ ^ 2 := hstep
        _ ≤ (K / C) * ((K / C) ^ j * ‖critical (f ⟨0, hpos⟩) c‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (ih hj') (by positivity)
        _ = (K / C) ^ (j + 1) * ‖critical (f ⟨0, hpos⟩) c‖ ^ 2 := by ring
  simpa [hmin, hmax] using hind (S.card - 1) (by omega)

public theorem pow_le_sq_dyn_of_scale_lowEnergy_finset {c : ℂ} (hc : c ∈ M) {K C : ℝ}
    (hK : 1 ≤ K) (hC : 0 < C) {S : Finset ℕ} (hne : S.Nonempty)
    (hS : ∀ n ∈ S, Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1) :
    (C / (2 * K)) ^ (S.card - 1) ≤ (2 * K * ‖dyn c (S.max' hne)‖) ^ 2 := by
  have hKpos : 0 < K := by linarith
  have h2Kpos : 0 < 2 * K := by positivity
  have hlowS : ∀ n ∈ S, LowEnergyScale c (2 * K) C n := fun n hn ↦
    lowEnergyScale_of_scale (hS n hn).1 (hS n hn).2
  have hdrop := norm_critical_sq_le_pow_of_lowEnergy_finset h2Kpos hC hne hlowS
  have hmin_bd : ‖critical (S.min' hne) c‖ ≤ 2 := critical_bound hc (S.min' hne)
  have hmin_sq : ‖critical (S.min' hne) c‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (critical (S.min' hne) c)]
  have hdrop4 : ‖critical (S.max' hne) c‖ ^ 2 ≤ (2 * K / C) ^ (S.card - 1) * 4 :=
    hdrop.trans (mul_le_mul_of_nonneg_left hmin_sq (by positivity))
  have hs_max : Scale c (S.max' hne) ‖critical (S.max' hne) c‖ K := (hS _ (Finset.max'_mem S hne)).1
  have hfl : 1 ≤ K * ‖dyn c (S.max' hne)‖ * ‖critical (S.max' hne) c‖ :=
    critical_lower_of_scale_dyn hs_max
  have hfl_sq : 1 ≤ (K * ‖dyn c (S.max' hne)‖) ^ 2 * ‖critical (S.max' hne) c‖ ^ 2 := by
    have hsq : (1 : ℝ) ^ 2 ≤ (K * ‖dyn c (S.max' hne)‖ * ‖critical (S.max' hne) c‖) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hfl 2
    linarith [show (K * ‖dyn c (S.max' hne)‖ * ‖critical (S.max' hne) c‖) ^ 2 =
      (K * ‖dyn c (S.max' hne)‖) ^ 2 * ‖critical (S.max' hne) c‖ ^ 2 by ring]
  have hcomb : 1 ≤ (2 * K * ‖dyn c (S.max' hne)‖) ^ 2 * (2 * K / C) ^ (S.card - 1) := by
    calc 1 ≤ (K * ‖dyn c (S.max' hne)‖) ^ 2 * ‖critical (S.max' hne) c‖ ^ 2 := hfl_sq
      _ ≤ (K * ‖dyn c (S.max' hne)‖) ^ 2 * ((2 * K / C) ^ (S.card - 1) * 4) :=
          mul_le_mul_of_nonneg_left hdrop4 (sq_nonneg _)
      _ = (2 * K * ‖dyn c (S.max' hne)‖) ^ 2 * (2 * K / C) ^ (S.card - 1) := by ring
  have hpow_pos : 0 < (C / (2 * K)) ^ (S.card - 1) := by positivity
  have hinv : (2 * K / C) ^ (S.card - 1) * (C / (2 * K)) ^ (S.card - 1) = 1 := by
    rw [← mul_pow]
    have h1 : 2 * K / C * (C / (2 * K)) = 1 := by field_simp [hC.ne', h2Kpos.ne']
    rw [h1, one_pow]
  have hmul := mul_le_mul_of_nonneg_right hcomb hpow_pos.le
  rw [one_mul, mul_assoc, hinv, mul_one] at hmul
  exact hmul

/-- **Unconditional finiteness for bounded-`dyn` parameters**: if `c ∈ M` has uniformly bounded
`‖dyn c n‖ ≤ B`, then for every `K ≥ 1` and `C > 2 * K`, there are only **finitely many** scales `n`
with `Scale c n ‖critical n c‖ K` and `C * Weight.energy c n ≤ 1` (requiring neither
`Subexponential c` nor `Contacts.Deep`). -/
public theorem finite_scale_lowEnergy_of_bounded_dyn {c : ℂ} (hc : c ∈ M) {K C B : ℝ}
    (hK : 1 ≤ K) (hC : 2 * K < C) (hB : ∀ n : ℕ, ‖dyn c n‖ ≤ B) :
    {n : ℕ | Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1}.Finite := by
  have hKpos : 0 < K := by linarith
  have hCpos : 0 < C := by linarith
  have hratio : 1 < C / (2 * K) := (one_lt_div (by positivity)).mpr hC
  have hB0 : 0 ≤ B := le_trans (norm_nonneg (dyn c 0)) (hB 0)
  have hcard_bd : ∃ M₀ : ℕ, ∀ S : Finset ℕ,
      (∀ n ∈ S, Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1) → S.card ≤ M₀ := by
    obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually_gt_atTop
      ((2 * K * B) ^ 2)).exists
    refine ⟨m + 1, fun S hS ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hpow := pow_le_sq_dyn_of_scale_lowEnergy_finset hc hK hCpos hne hS
    have hdyn_le : ‖dyn c (S.max' hne)‖ ≤ B := hB (S.max' hne)
    have hsq_le : (2 * K * ‖dyn c (S.max' hne)‖) ^ 2 ≤ (2 * K * B) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdyn_le (by positivity)) 2
    have hpow_mono : (C / (2 * K)) ^ m ≤ (C / (2 * K)) ^ (S.card - 1) :=
      pow_le_pow_right₀ hratio.le (by omega)
    linarith [hpow_mono.trans (hpow.trans hsq_le)]
  rcases hcard_bd with ⟨M₀, hM₀⟩
  by_contra hinf
  have hInf : ({n : ℕ | Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1}).Infinite := hinf
  obtain ⟨S, hSsub, hScard⟩ := hInf.exists_subset_card_eq (M₀ + 1)
  have hle := hM₀ S fun n hn ↦ hSsub hn
  omega

/-- For any bounded-`dyn` parameter `c ∈ M \ attracting`, **all but finitely many**
`DeepBoundedScale c K L n` scales are `EnergyExplosion`s (for any `C > 2 * K`). -/
public theorem eventually_energyExplosion_of_bounded_dyn {c : ℂ} (hc : c ∈ M) (hna : c ∉ attracting)
    {K L C B : ℝ} (hK : 1024 ≤ K) (hL : 1000 ≤ L) (hC : 2 * K < C)
    (hB : ∀ n : ℕ, ‖dyn c n‖ ≤ B) :
    ∀ᶠ n in atTop, DeepBoundedScale c K L n → EnergyExplosion c K L C n := by
  have hfin := finite_scale_lowEnergy_of_bounded_dyn hc (by linarith : 1 ≤ K) hC hB
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N₀] with n hn hdb
  refine ⟨hdb, ?_⟩
  by_contra hle
  push Not at hle
  have hdeep1000 : Contacts.Deep c n 1000 := fun i hi ↦
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (hdb.2.2 i hi)
  have hfloor : 1 / 1024 < ‖model n c‖ :=
    Rescaling.Span.Motion.floor hna hdeep1000
  have hlower : 1 ≤ K * ‖model n c‖ := by
    nlinarith [norm_nonneg (model n c)]
  have hs : Scale c n ‖critical n c‖ K :=
    ⟨by linarith, rfl, hdb.2.1, hlower⟩
  have hmem : n ∈ {m : ℕ | Scale c m ‖critical m c‖ K ∧ C * Weight.energy c m ≤ 1} := ⟨hs, hle⟩
  exact hn.not_ge (hN₀ hmem)

/-- **Unconditional exact zero density for `SubexponentialDyn` parameters** (no `Subexponential c`,
no `Contacts.Deep`): for every `c ∈ M` with zero upper Lyapunov exponent, every `K ≥ 1`, and every
`C > 2 * K`, the natural density of `{n | Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1}`
is `0`. -/
public theorem scale_lowEnergy_density_zero_of_subexponentialDyn {c : ℂ} (hc : c ∈ M) {K C : ℝ}
    (hK : 1 ≤ K) (hC : 2 * K < C) (hdyn : SubexponentialDyn c) :
    Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter
          (fun n ↦ Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1)).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  have hKpos : 0 < K := by linarith
  have hCpos : 0 < C := by linarith
  have hratio : 1 < C / (2 * K) := (one_lt_div (by positivity)).mpr hC
  have hlog_pos : 0 < Real.log (C / (2 * K)) := Real.log_pos hratio
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (ε / 4) * Real.log (C / (2 * K))
  have hδ : 0 < δ := by positivity
  let μ : ℝ := Real.exp δ
  have hμ : 1 < μ := Real.one_lt_exp_iff.mpr hδ
  have hlogμ : Real.log μ = δ := Real.log_exp δ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hdyn μ hμ)
  let A : ℝ := (N₀ : ℝ) + 1 + 2 * Real.log (2 * K) / Real.log (C / (2 * K))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (2 * A / ε) 1)
  refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := (le_max_right N₁ 1).trans hN
    exact_mod_cast (by omega : 0 < N)
  set S := (Finset.Icc 1 N).filter
    (fun n ↦ Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  set S₁ := S.filter (fun n ↦ n < N₀)
  set S₂ := S.filter (fun n ↦ N₀ ≤ n)
  have hcard_split : S.card ≤ N₀ + S₂.card := by
    have h1 : S.card = S₁.card + S₂.card := by
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun n _ hlt hge ↦ by omega
      have hunion : S₁ ∪ S₂ = S := by
        ext n
        simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hlt : n < N₀
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, by omega⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hS1_le : S₁.card ≤ N₀ := by
      have hsub : S₁ ⊆ Finset.range N₀ := fun n hn ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  have hS2_bd : (S₂.card : ℝ) ≤
      1 + (2 * Real.log (2 * K) + 2 * (N : ℝ) * δ) / Real.log (C / (2 * K)) := by
    by_cases hne : S₂.Nonempty
    · have hS2_prop : ∀ n ∈ S₂, Scale c n ‖critical n c‖ K ∧ C * Weight.energy c n ≤ 1 :=
        fun n hn ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hpow := pow_le_sq_dyn_of_scale_lowEnergy_finset hc hK hCpos hne hS2_prop
      have hmax_mem : S₂.max' hne ∈ S₂ := Finset.max'_mem S₂ hne
      have hmax_ge : N₀ ≤ S₂.max' hne := (Finset.mem_filter.mp hmax_mem).2
      have hmax_le : S₂.max' hne ≤ N :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmax_mem).1).1).2
      have hdyn_max : ‖dyn c (S₂.max' hne)‖ ≤ μ ^ N :=
        (hN₀ _ hmax_ge).trans (pow_le_pow_right₀ hμ.le hmax_le)
      have hsq_le : (2 * K * ‖dyn c (S₂.max' hne)‖) ^ 2 ≤ (2 * K * μ ^ N) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hdyn_max (by positivity)) 2
      have hpow_le : (C / (2 * K)) ^ (S₂.card - 1) ≤ (2 * K * μ ^ N) ^ 2 :=
        hpow.trans hsq_le
      have hlog := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, hlogμ] at hlog
      have hcard_ge1 : 1 ≤ S₂.card := Finset.card_pos.mpr hne
      have hcast : ((S₂.card - 1 : ℕ) : ℝ) = (S₂.card : ℝ) - 1 := by
        rw [Nat.cast_sub hcard_ge1, Nat.cast_one]
      rw [hcast] at hlog
      have hdiv : (S₂.card : ℝ) - 1 ≤
          (2 * (Real.log (2 * K) + (N : ℝ) * δ)) / Real.log (C / (2 * K)) := by
        rw [le_div_iff₀ hlog_pos]
        linarith
      have heq : (2 * (Real.log (2 * K) + (N : ℝ) * δ)) / Real.log (C / (2 * K)) =
          (2 * Real.log (2 * K) + 2 * (N : ℝ) * δ) / Real.log (C / (2 * K)) := by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have hlog2K : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
      positivity
  have hS_bd : (S.card : ℝ) ≤ A + (ε / 2) * (N : ℝ) := by
    have hsplit_r : (S.card : ℝ) ≤ (N₀ : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hcard_split
    have hterm : (2 * (N : ℝ) * δ) / Real.log (C / (2 * K)) = (ε / 2) * (N : ℝ) := by
      dsimp [δ]
      field_simp [hlog_pos.ne']
      ring
    have hadd : (2 * Real.log (2 * K) + 2 * (N : ℝ) * δ) / Real.log (C / (2 * K)) =
        2 * Real.log (2 * K) / Real.log (C / (2 * K)) + (ε / 2) * (N : ℝ) := by
      rw [add_div, hterm]
    dsimp [A]
    linarith
  have hA_div : A / (N : ℝ) < ε / 2 := by
    have hN_gt : 2 * A / ε < (N : ℝ) := by
      have h1 : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left N₁ 1).trans hN
      exact (lt_of_le_of_lt (le_max_left _ _) hN₁).trans_le h1
    rw [div_lt_iff₀ hNpos]
    have hmul : 2 * A < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    linarith
  calc (S.card : ℝ) / (N : ℝ)
      ≤ (A + (ε / 2) * (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hS_bd hNpos.le
    _ = A / (N : ℝ) + ε / 2 := by field_simp [hNpos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-! ### 3. Density-1 energy-explosion dichotomy and earlier small-weight witnesses -/

/-- For every `K ≥ 1024` and `α > 0`, there exist `L ≥ 6000` and `C ≥ 1` such that at every
`Subexponential` parameter `c ∈ M \ attracting`, the non-exploding `DeepBoundedScale` count is
eventually `< α * N`. -/
public theorem energyExplosion_count_gap_eventually_lt {K α : ℝ}
    (hK : 1024 ≤ K) (hα : 0 < α) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ}, c ∈ M → c ∉ attracting → Subexponential c →
        ∀ᶠ (N : ℕ) in atTop,
          ((((Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L n)).card : ℝ) -
           (((Finset.Icc 1 N).filter (fun n ↦ EnergyExplosion c K L C n)).card : ℝ)) <
            α * (N : ℝ) := by
  obtain ⟨L, C, hL, hC, hgood⟩ := goodScale_count_eventually_lt (by linarith : 1 ≤ K) hα
  refine ⟨L, C, hL, hC, fun {c} hc hna hsub ↦ ?_⟩
  filter_upwards [hgood hc hsub] with N hN
  set D := (Finset.Icc 1 N).filter (fun n ↦ DeepBoundedScale c K L n)
  set E := (Finset.Icc 1 N).filter (fun n ↦ EnergyExplosion c K L C n)
  set G := (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n)
  have hEsub : E ⊆ D := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hdb, _⟩
    exact Finset.mem_filter.mpr ⟨hIcc, hdb⟩
  have hdiff_sub : D \ E ⊆ G := fun n hn ↦ by
    rw [Finset.mem_sdiff] at hn
    rcases Finset.mem_filter.mp hn.1 with ⟨hIcc, hdb⟩
    have hle : C * Weight.energy c n ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hn.2 (Finset.mem_filter.mpr ⟨hIcc, hdb, hgt⟩)
    have hdeep1000 : Contacts.Deep c n 1000 := fun i hi ↦
      (mul_le_mul_of_nonneg_right (by linarith : (1000 : ℝ) ≤ L) (norm_nonneg _)).trans (hdb.2.2 i hi)
    have hfloor : 1 / 1024 < ‖model n c‖ :=
      Rescaling.Span.Motion.floor hna hdeep1000
    have hlower : 1 ≤ K * ‖model n c‖ := by
      nlinarith [norm_nonneg (model n c)]
    exact Finset.mem_filter.mpr ⟨hIcc, hdb.1, ⟨by linarith, rfl, hdb.2.1, hlower⟩, hdb.2.2, hle⟩
  have hcard : D.card - E.card ≤ G.card := by
    rw [← Finset.card_sdiff_of_subset hEsub]
    exact Finset.card_le_card hdiff_sub
  have hcard_r : (D.card : ℝ) - (E.card : ℝ) ≤ (G.card : ℝ) := by
    have hle : E.card ≤ D.card := Finset.card_le_card hEsub
    rw [← Nat.cast_sub hle]
    exact_mod_cast hcard
  exact hcard_r.trans_lt hN

/-- Every `EnergyExplosion c K L C n` forces an earlier return `i < n` with small return weight
`‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖ < C * n * ‖critical n c‖ ^ 2` and small multiplier
`‖dyn c (i + 1)‖ < (C / L ^ 2) * n`. -/
public theorem exists_small_weight_of_energyExplosion {c : ℂ} {K L C : ℝ} {n : ℕ}
    (hL : 0 < L) (hC : 0 < C) (h : EnergyExplosion c K L C n) :
    ∃ i < n,
      ‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖ < C * (n : ℝ) * ‖critical n c‖ ^ 2 ∧
      ‖dyn c (i + 1)‖ < (C / L ^ 2) * (n : ℝ) := by
  rcases h with ⟨⟨hn_pos, _, hdeep⟩, hexp⟩
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have henergy : 1 / C < Weight.energy c n := (div_lt_iff₀ hC).mpr (by linarith)
  have hex : ∃ i ∈ Finset.range n, 1 / (C * (n : ℝ)) < Weight.term c n i := by
    by_contra hall
    push Not at hall
    have hsum : Weight.energy c n ≤ ∑ _i ∈ Finset.range n, (1 / (C * (n : ℝ))) :=
      Finset.sum_le_sum hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hsimp : (n : ℝ) * (1 / (C * (n : ℝ))) = 1 / C := by field_simp [hn_rpos.ne', hC.ne']
    linarith
  rcases hex with ⟨i, hi_mem, hi_gt⟩
  have hi_lt : i < n := Finset.mem_range.mp hi_mem
  have hterm_pos : 0 < Weight.term c n i := lt_trans (by positivity) hi_gt
  have hterm_eq : Weight.term c n i =
      ‖critical n c‖ ^ 2 / (‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖) := by
    unfold Weight.term
    rw [div_pow, div_div]
  have hden_pos : 0 < ‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖ := by
    by_contra h0
    push Not at h0
    have hzero : ‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖ = 0 := le_antisymm h0 (by positivity)
    rw [hterm_eq, hzero, div_zero] at hterm_pos
    exact lt_irrefl _ hterm_pos
  have hi_gt' : 1 / (C * (n : ℝ)) < ‖critical n c‖ ^ 2 / (‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖) := by
    rwa [← hterm_eq]
  rw [div_lt_div_iff₀ (by positivity) hden_pos, one_mul] at hi_gt'
  have hdeep_i : L * ‖critical n c‖ ≤ ‖critical i c‖ := hdeep i hi_lt
  have hdeep_sq : L ^ 2 * ‖critical n c‖ ^ 2 ≤ ‖critical i c‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hdeep_i 2
    linarith [show (L * ‖critical n c‖) ^ 2 = L ^ 2 * ‖critical n c‖ ^ 2 by ring]
  have hcrit_pos : 0 < ‖critical n c‖ ^ 2 := by
    by_contra h0
    push Not at h0
    have hzero : ‖critical n c‖ ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    rw [hzero, zero_mul] at hi_gt'
    linarith
  have hdyn_pos : 0 < ‖dyn c (i + 1)‖ := by
    by_contra h0
    push Not at h0
    have hzero : ‖dyn c (i + 1)‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [hzero, mul_zero] at hden_pos
    exact lt_irrefl _ hden_pos
  have hmul_bd : L ^ 2 * ‖critical n c‖ ^ 2 * ‖dyn c (i + 1)‖ < C * (n : ℝ) * ‖critical n c‖ ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdeep_sq hdyn_pos.le) (by linarith)
  have hL2_dyn : L ^ 2 * ‖dyn c (i + 1)‖ < C * (n : ℝ) := by
    have h1 : (L ^ 2 * ‖dyn c (i + 1)‖) * ‖critical n c‖ ^ 2 < (C * (n : ℝ)) * ‖critical n c‖ ^ 2 := by
      linarith
    exact lt_of_mul_lt_mul_right h1 hcrit_pos.le
  have hdyn_bd : ‖dyn c (i + 1)‖ < (C / L ^ 2) * (n : ℝ) := by
    rw [show (C / L ^ 2) * (n : ℝ) = (C * (n : ℝ)) / L ^ 2 by ring, lt_div_iff₀ (sq_pos_of_pos hL)]
    linarith
  exact ⟨i, hi_lt, by linarith, hdyn_bd⟩

/-! ### 4. Dynamic-depth (non-summable) zero-area criteria -/

public lemma goodScale_of_dynamicDepth {c : ℂ} {n : ℕ} {K L C L' : ℝ}
    (hna : c ∉ attracting) (hK : 1024 ≤ K) (hL : 1000 ≤ L) (hC : 0 ≤ C) (hLL' : L ≤ L')
    (hCS : C * ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ L' ^ 2)
    (hdb : DeepBoundedScale c K L' n) :
    GoodScale c K L C n :=
  goodScale_of_nonattracting_deep_summable hna hK hL hC hLL' hCS le_rfl hdb

/-- **Dynamic-depth zero-area criterion** (no summability of `‖dyn c (i + 1)‖⁻¹` required):
positive upper density of bounded-model returns whose depth `L'` dominates
`√(C * ∑_{i < n} ‖dyn c (i + 1)‖⁻¹)` has planar measure zero among `InfiniteReturns`. -/
public theorem infiniteReturns_dynamicDepth_null {K α : ℝ}
    (hK : 1024 ≤ K) (hα : 0 < α) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        ∃ᶠ (N : ℕ) in atTop,
          α * (N : ℝ) ≤
            (((Finset.Icc 1 N).filter (fun n ↦
              ∃ L' : ℝ, L ≤ L' ∧
                C * ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ L' ^ 2 ∧
                DeepBoundedScale c K L' n)).card : ℝ)} = 0 := by
  obtain ⟨L, C, hL, hC, hnull⟩ :=
    infiniteReturns_positive_goodScale_density_null (by linarith : 1 ≤ K) hα
  refine ⟨L, C, hL, hC, measure_mono_null (fun c hc ↦ ?_) hnull⟩
  rcases hc with ⟨hir, hfreq⟩
  have hna : c ∉ attracting := hir.exceptional_mem.2
  refine ⟨hir, hfreq.mono fun N hN ↦ hN.trans ?_⟩
  have hsub :
      (Finset.Icc 1 N).filter (fun n ↦
        ∃ L' : ℝ, L ≤ L' ∧
          C * ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ L' ^ 2 ∧
          DeepBoundedScale c K L' n) ⊆
      (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, L', hLL', hCS, hdb⟩
    exact Finset.mem_filter.mpr
      ⟨hIcc, goodScale_of_dynamicDepth hna hK (by linarith) (by linarith) hLL' hCS hdb⟩
  exact_mod_cast Finset.card_le_card hsub

/-- **Bounded-below multiplier + `√n`-deep return zero-area criterion** (no summability at all):
even when `∑ ‖dyn c (i + 1)‖⁻¹` diverges linearly (`c₀ ≤ ‖dyn c (i + 1)‖`), positive upper density
of `M₀ * √n`-deep bounded-model returns has planar measure zero among `InfiniteReturns`. -/
public theorem infiniteReturns_sqrtDepth_boundedBelow_null {K α c₀ : ℝ}
    (hK : 1024 ≤ K) (hα : 0 < α) (hc₀ : 0 < c₀) :
    ∃ M₀ : ℝ, 6000 ≤ M₀ ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        (∀ i : ℕ, c₀ ≤ ‖dyn c (i + 1)‖) ∧
        ∃ᶠ (N : ℕ) in atTop,
          α * (N : ℝ) ≤
            (((Finset.Icc 1 N).filter (fun n : ℕ ↦
              DeepBoundedScale c K (M₀ * Real.sqrt (n : ℝ)) n)).card : ℝ)} = 0 := by
  obtain ⟨L, C, hL, hC, hnull⟩ := infiniteReturns_dynamicDepth_null hK hα
  let M₀ : ℝ := max L (Real.sqrt (C / c₀))
  refine ⟨M₀, hL.trans (le_max_left _ _), measure_mono_null (fun c hc ↦ ?_) hnull⟩
  rcases hc with ⟨hir, hlow, hfreq⟩
  refine ⟨hir, hfreq.mono fun N hN ↦ hN.trans ?_⟩
  have hsub :
      (Finset.Icc 1 N).filter (fun n : ℕ ↦ DeepBoundedScale c K (M₀ * Real.sqrt (n : ℝ)) n) ⊆
      (Finset.Icc 1 N).filter (fun n : ℕ ↦
        ∃ L' : ℝ, L ≤ L' ∧
          C * ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ L' ^ 2 ∧
          DeepBoundedScale c K L' n) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hdb⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hIcc).1
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hn1
    have hL_le : L ≤ M₀ * Real.sqrt (n : ℝ) := by
      calc L ≤ M₀ := le_max_left _ _
        _ = M₀ * 1 := by ring
        _ ≤ M₀ * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_ge1 (by linarith [le_max_left L (Real.sqrt (C / c₀))])
    have hsum_le : ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ (n : ℝ) / c₀ := by
      calc ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹
          ≤ ∑ _i ∈ Finset.range n, c₀⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ inv_anti₀ hc₀ (hlow i)
        _ = (n : ℝ) / c₀ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
    have hM₀_sq : C / c₀ ≤ M₀ ^ 2 := by
      have h1 : Real.sqrt (C / c₀) ≤ M₀ := le_max_right _ _
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hCS : C * ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹ ≤ (M₀ * Real.sqrt (n : ℝ)) ^ 2 := by
      have hsq : (M₀ * Real.sqrt (n : ℝ)) ^ 2 = M₀ ^ 2 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hsq]
      calc C * ∑ i ∈ Finset.range n, (‖dyn c (i + 1)‖)⁻¹
          ≤ C * ((n : ℝ) / c₀) := mul_le_mul_of_nonneg_left hsum_le (by linarith)
        _ = (C / c₀) * (n : ℝ) := by ring
        _ ≤ M₀ ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hM₀_sq (by positivity)
    exact Finset.mem_filter.mpr ⟨hIcc, M₀ * Real.sqrt (n : ℝ), hL_le, hCS, hdb⟩
  exact_mod_cast Finset.card_le_card hsub

/-- **Cumulative-weight dominance zero-area criterion**: positive upper density of
`DeepBoundedScale c K L n` scales where `‖critical n c‖ ^ 2 * cumWeight c n ≤ 1 / C` has
planar measure zero among `InfiniteReturns`. -/
public theorem infiniteReturns_cumWeight_null {K α : ℝ}
    (hK : 1024 ≤ K) (hα : 0 < α) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        ∃ᶠ (N : ℕ) in atTop,
          α * (N : ℝ) ≤
            (((Finset.Icc 1 N).filter (fun n ↦
              DeepBoundedScale c K L n ∧ C * ‖critical n c‖ ^ 2 * cumWeight c n ≤ 1)).card : ℝ)} = 0 := by
  obtain ⟨L, C, hL, hC, hnull⟩ :=
    infiniteReturns_positive_goodScale_density_null (by linarith : 1 ≤ K) hα
  refine ⟨L, C, hL, hC, measure_mono_null (fun c hc ↦ ?_) hnull⟩
  rcases hc with ⟨hir, hfreq⟩
  have hna : c ∉ attracting := hir.exceptional_mem.2
  refine ⟨hir, hfreq.mono fun N hN ↦ hN.trans ?_⟩
  have hsub :
      (Finset.Icc 1 N).filter (fun n ↦
        DeepBoundedScale c K L n ∧ C * ‖critical n c‖ ^ 2 * cumWeight c n ≤ 1) ⊆
      (Finset.Icc 1 N).filter (fun n ↦ GoodScale c K L C n) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hdb, hcw⟩
    have hdeep1000 : Contacts.Deep c n 1000 := fun i hi ↦
      (mul_le_mul_of_nonneg_right (by linarith : (1000 : ℝ) ≤ L) (norm_nonneg _)).trans (hdb.2.2 i hi)
    have hfloor : 1 / 1024 < ‖model n c‖ :=
      Rescaling.Span.Motion.floor hna hdeep1000
    have hlower : 1 ≤ K * ‖model n c‖ := by
      nlinarith [norm_nonneg (model n c)]
    have he : C * Weight.energy c n ≤ 1 := by
      rw [weight_energy_eq_sq_mul_cumWeight]
      linarith
    exact Finset.mem_filter.mpr ⟨hIcc, hdb.1, ⟨by linarith, rfl, hdb.2.1, hlower⟩, hdb.2.2, he⟩
  exact_mod_cast Finset.card_le_card hsub

end
end MandelbrotArea.Periods
