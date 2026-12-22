module

public import MandelbrotArea.QuadTransferWeightExplosion
public import MandelbrotArea.RimReturnGapFoldTail
public import MandelbrotArea.RimReturnGapFoldBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Duality between Quadratic-Transfer Energy and Fold-Tail Rates, and Slow-Recurrence Zero Density

This module establishes two new analytical bridges attacking the residual `EnergyExplosion`
regime left by `QuadTransferWeightExplosion`:

1. **Exact algebraic duality between `FoldScale.rate` and `Weight.term`**:
   For every `c ∉ attracting` and all `n i : ℕ`, the fold-tail burden term
   `‖critical n c‖ ^ 2 * FoldScale.rate c i` (from `RimReturnGapFoldTail`) and the
   quadratic-transfer energy term `Weight.term c n i` (from `QuadBandEnergy`) satisfy the
   multiplier-free exact complementarity identity
   `(‖critical n c‖ ^ 2 * FoldScale.rate c i) * Weight.term c n i = (‖critical n c‖ / ‖critical i c‖) ^ 4 / 4`.
   Consequently:
   - On every finite set `S : Finset ℕ`, Cauchy-Schwarz yields
     `(∑ i ∈ S, (‖critical n c‖ / ‖critical i c‖) ^ 2) ^ 2 ≤ 4 * (∑ i ∈ S, ‖critical n c‖ ^ 2 * rate c i) * (∑ i ∈ S, Weight.term c n i)`.
   - Combined with `FoldScale.uniform` (`RimReturnGapFoldBound`), every shielded scale `n`
     (`Shielded c n B`) satisfies the unconditional lower bounds
     `(‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * A) ≤ Weight.term c n i` for all `i < n` and
     `(∑ i ∈ Finset.range n, (‖critical n c‖ / ‖critical i c‖) ^ 4) / (4 * A) ≤ Weight.energy c n`.

2. **`Active`-free finite-resonance zero-area criteria & high-`Weight.term` duality**:
   - Eliminating `Active` and `Folds.Encounter` from `FoldScale.tail_coverage` yields a pure
     dynamical zero-area criterion: if infinitely often at shielded proximity-drop returns `n`,
     deleting at most `k` indices `J` leaves `L ^ (2 ^ k) * ∑ i ∈ range n \ J, ‖c_n‖^2 * rate c i ≤ 1`,
     then `Ample c` (and the set of such `InfiniteReturns` parameters has planar measure zero).
   - Translating through the exact duality yields a complementary **high-`Weight.term`**
     zero-area criterion: if infinitely often at shielded proximity-drop returns `n`, outside at
     most `k` indices `J` every `i ∈ range n \ J` has
     `(L ^ (2 ^ k) * n / 4) * (‖c_n‖ / ‖c_i‖) ^ 4 ≤ Weight.term c n i` (or the sharper
     reciprocal-sum bound), then `Ample c` (planar measure zero on `InfiniteReturns`).

3. **Sharp contrapositive obstruction on `¬Ample c`**:
   For every `c ∉ attracting` with `¬Ample c` and every `k : ℕ`, eventually at every shielded
   proximity-drop return `n`, the active fold set `I` from `FoldScale.burden` has **`k < I.card`**
   (unboundedly many simultaneous active returns), and after deleting any `J` with `J.card ≤ k`
   there exists `i ∈ I \ J` with
   `Weight.term c n i < (L ^ (2 ^ k) * n / 4) * (‖critical n c‖ / ‖critical i c‖) ^ 4`.

4. **Slow-recurrence (`SubexponentialCumWeight`) exact zero density and finiteness of `LowEnergyScale`**:
   Exploiting `cumWeight_ge_pow_mul_of_lowEnergy_finset` directly, for ANY parameter `c ≠ 0`
   satisfying `SubexponentialCumWeight c` (`∀ b > 1, ∀ᶠ N, cumWeight c N ≤ b ^ N`), the set
   `{n | LowEnergyScale c K C n}` has **exact natural density `0`** for ALL `K > 0` and ALL
   `C > 0` — dropping `c ∈ M`, `Scale`, `2 * K < C`, `Subexponential`, `SubexponentialDyn`,
   and `Contacts.Deep`. Bounded `cumWeight` forces finiteness; and subexponential reciprocal
   return weights imply `SubexponentialCumWeight`.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real BigOperators Classical

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.FoldScale

/-! ### 1. Exact algebraic duality between `FoldScale.rate` and `Weight.term` -/

/-- For `c ∉ attracting`, every dynamical multiplier `dyn c i` is nonzero. -/
public lemma dyn_ne_zero_of_not_attracting {c : ℂ} (hna : c ∉ attracting) :
    ∀ i : ℕ, dyn c i ≠ 0 := by
  intro i
  induction i with
  | zero =>
    simp [dyn, orbit]
  | succ i ih =>
    rw [dyn_succ]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (LocalSize.no_zero hna i)) ih

/-- Exact multiplier-free complementarity between `‖critical n c‖ ^ 2 * FoldScale.rate c i`
and `Weight.term c n i`. -/
public lemma foldRate_mul_weightTerm {c : ℂ} (hna : c ∉ attracting) (n i : ℕ) :
    (‖critical n c‖ ^ 2 * FoldScale.rate c i) * Weight.term c n i =
      (‖critical n c‖ / ‖critical i c‖) ^ 4 / 4 := by
  have hci : ‖critical i c‖ ≠ 0 := norm_ne_zero_iff.mpr (LocalSize.no_zero hna i)
  have hdi : ‖dyn c i‖ ≠ 0 := norm_ne_zero_iff.mpr (dyn_ne_zero_of_not_attracting hna i)
  unfold FoldScale.rate Weight.term
  rw [Rescaling.critical_step]
  field_simp [hci, hdi]
  ring

/-- `Weight.term c n i` is strictly positive whenever `c ∉ attracting`. -/
public lemma weightTerm_pos_of_not_attracting {c : ℂ} (hna : c ∉ attracting) (n i : ℕ) :
    0 < Weight.term c n i := by
  have hcn : 0 < ‖critical n c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna n)
  have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
  have hdi1 : 0 < ‖dyn c (i + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (i + 1))
  unfold Weight.term
  positivity

/-- `‖critical n c‖ ^ 2 * FoldScale.rate c i` is strictly positive whenever `c ∉ attracting`. -/
public lemma foldRate_mul_sq_pos_of_not_attracting {c : ℂ} (hna : c ∉ attracting) (n i : ℕ) :
    0 < ‖critical n c‖ ^ 2 * FoldScale.rate c i := by
  have hcn : 0 < ‖critical n c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna n)
  have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
  have hdi : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna i)
  unfold FoldScale.rate
  positivity

/-- Explicit inversion expressing `‖critical n c‖ ^ 2 * FoldScale.rate c i` in terms of
`Weight.term c n i`. -/
public lemma foldRate_eq_div_weightTerm {c : ℂ} (hna : c ∉ attracting) (n i : ℕ) :
    ‖critical n c‖ ^ 2 * FoldScale.rate c i =
      (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i) := by
  have hw : Weight.term c n i ≠ 0 := (weightTerm_pos_of_not_attracting hna n i).ne'
  have hmul := foldRate_mul_weightTerm hna n i
  rw [eq_div_iff (mul_ne_zero (by norm_num) hw)]
  linarith

/-- Explicit inversion expressing `Weight.term c n i` in terms of
`‖critical n c‖ ^ 2 * FoldScale.rate c i`. -/
public lemma weightTerm_eq_div_foldRate {c : ℂ} (hna : c ∉ attracting) (n i : ℕ) :
    Weight.term c n i =
      (‖critical n c‖ / ‖critical i c‖) ^ 4 /
        (4 * (‖critical n c‖ ^ 2 * FoldScale.rate c i)) := by
  have hr : ‖critical n c‖ ^ 2 * FoldScale.rate c i ≠ 0 :=
    (foldRate_mul_sq_pos_of_not_attracting hna n i).ne'
  have hmul := foldRate_mul_weightTerm hna n i
  rw [eq_div_iff (mul_ne_zero (by norm_num) hr)]
  linarith

/-- Cauchy-Schwarz duality on any finite index set `S`: the sum of squared critical-orbit ratios
is controlled by the geometric mean of the fold-rate sum and the quadratic-transfer energy sum. -/
public theorem cauchy_schwarz_foldRate_weightTerm {c : ℂ} (hna : c ∉ attracting)
    (n : ℕ) (S : Finset ℕ) :
    (∑ i ∈ S, (‖critical n c‖ / ‖critical i c‖) ^ 2) ^ 2 ≤
      4 * (∑ i ∈ S, ‖critical n c‖ ^ 2 * FoldScale.rate c i) *
        (∑ i ∈ S, Weight.term c n i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i ↦ Real.sqrt (‖critical n c‖ ^ 2 * FoldScale.rate c i))
    (fun i ↦ Real.sqrt (Weight.term c n i))
  have hterm : ∀ i ∈ S,
      Real.sqrt (‖critical n c‖ ^ 2 * FoldScale.rate c i) * Real.sqrt (Weight.term c n i) =
        (‖critical n c‖ / ‖critical i c‖) ^ 2 / 2 := by
    intro i _
    have hr : 0 ≤ ‖critical n c‖ ^ 2 * FoldScale.rate c i :=
      mul_nonneg (sq_nonneg _) (FoldScale.rate_nonneg c i)
    rw [← Real.sqrt_mul hr, foldRate_mul_weightTerm hna n i]
    have hq : (‖critical n c‖ / ‖critical i c‖) ^ 4 / 4 =
        ((‖critical n c‖ / ‖critical i c‖) ^ 2 / 2) ^ 2 := by ring
    rw [hq, Real.sqrt_sq (by positivity)]
  have hsq1 : ∀ i ∈ S,
      Real.sqrt (‖critical n c‖ ^ 2 * FoldScale.rate c i) ^ 2 =
        ‖critical n c‖ ^ 2 * FoldScale.rate c i := fun i _ ↦
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) (FoldScale.rate_nonneg c i))
  have hsq2 : ∀ i ∈ S,
      Real.sqrt (Weight.term c n i) ^ 2 = Weight.term c n i := fun i _ ↦
    Real.sq_sqrt (weightTerm_pos_of_not_attracting hna n i).le
  rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2] at hcs
  rw [← Finset.sum_div, div_pow] at hcs
  norm_num at hcs
  linarith

/-- At every shielded scale `n`, `FoldScale.uniform` plus exact duality gives an unconditional
lower bound on every `Weight.term c n i` (`i < n`) in terms of the 4th power of the critical-orbit
ratio. -/
public theorem weightTerm_ge_of_shielded {B : ℝ} (hB : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Shielded c n B →
      ∀ i < n, (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * A) ≤ Weight.term c n i := by
  obtain ⟨A, hA, hU⟩ := FoldScale.uniform hB
  refine ⟨A, hA, fun {c n} hna hsh i hi ↦ ?_⟩
  have hApos : 0 < A := by linarith
  have hr_pos := foldRate_mul_sq_pos_of_not_attracting hna n i
  have hr_le : ‖critical n c‖ ^ 2 * FoldScale.rate c i ≤ A := (hU hna hsh).1 i hi
  rw [weightTerm_eq_div_foldRate hna n i]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Summing `weightTerm_ge_of_shielded` over `i < n` gives an unconditional shielded lower bound
on `Weight.energy c n`. -/
public theorem weightEnergy_ge_of_shielded {B : ℝ} (hB : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Shielded c n B →
      (∑ i ∈ Finset.range n, (‖critical n c‖ / ‖critical i c‖) ^ 4) / (4 * A) ≤
        Weight.energy c n := by
  obtain ⟨A, hA, hW⟩ := weightTerm_ge_of_shielded hB
  refine ⟨A, hA, fun {c n} hna hsh ↦ ?_⟩
  unfold Weight.energy
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i hi ↦ hW hna hsh i (Finset.mem_range.mp hi)

/-! ### 2. `Active`-free finite-resonance zero-area criteria & high-`Weight.term` duality -/

/-- Every `Active` set at scale `n` is a subset of `Finset.range n`. -/
public lemma active_subset_range {c : ℂ} {n : ℕ} {R : ℝ} {I : Finset ℕ}
    (hI : Active c n R I) : I ⊆ Finset.range n := fun i hi ↦
  Finset.mem_range.mpr (hI i hi).1

/-- `Active`-free finite-resonance fold-rate criterion for `Ample c`: deleting at most `k`
indices `J` from `Finset.range n` suffices, with no `Active` or `Folds.Encounter` hypothesis. -/
public theorem ample_of_frequently_finite_resonant_foldRate {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ k : ℕ,
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
        ∃ J : Finset ℕ, J.card ≤ k ∧
          L ^ (2 ^ k : ℕ) *
            ∑ i ∈ Finset.range n \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c i ≤ 1) →
      Ample c := by
  obtain ⟨L, hL, hcov⟩ := FoldScale.tail_coverage hδ hB
  refine ⟨L, hL, fun {c} hna k hfreq ↦ hcov hna k ?_⟩
  refine hfreq.mono fun n ⟨m, hm, hsh, hprox, J, hJ, hsum⟩ ↦ ⟨m, hm, hsh, hprox, J, hJ, ?_⟩
  intro I hI
  have hsub : I \ J ⊆ Finset.range n \ J := Finset.sdiff_subset_sdiff (active_subset_range hI) subset_rfl
  have hle : ∑ i ∈ I \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c i ≤
      ∑ i ∈ Finset.range n \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
      mul_nonneg (sq_nonneg _) (FoldScale.rate_nonneg c i)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hsum

/-- Unconditional planar measure zero for `InfiniteReturns` parameters satisfying the
`Active`-free finite-resonance fold-rate tail criterion. -/
public theorem infiniteReturns_finite_resonant_foldRate_null {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧
      volume {c : ℂ | InfiniteReturns c ∧ ∃ k : ℕ,
        ∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
          (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
          ∃ J : Finset ℕ, J.card ≤ k ∧
            L ^ (2 ^ k : ℕ) *
              ∑ i ∈ Finset.range n \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c i ≤ 1} = 0 := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_finite_resonant_foldRate hδ hB
  refine ⟨L, hL, measure_mono_null ?_ infiniteReturns_ample_null⟩
  rintro c ⟨hinf, k, hfreq⟩
  exact ⟨hinf, hamp hinf.exceptional_mem.2 k hfreq⟩

/-- Dual high-`Weight.term` criterion for `Ample c`: if infinitely often at shielded
proximity-drop returns `n`, outside at most `k` exceptional indices `J` the reciprocal
`Weight.term` sum is bounded by `L ^ (-(2 ^ k))`, then `Ample c`. -/
public theorem ample_of_frequently_high_weightTerm_sum {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ k : ℕ,
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
        ∃ J : Finset ℕ, J.card ≤ k ∧
          L ^ (2 ^ k : ℕ) *
            ∑ i ∈ Finset.range n \ J,
              (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i) ≤ 1) →
      Ample c := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_finite_resonant_foldRate hδ hB
  refine ⟨L, hL, fun {c} hna k hfreq ↦ hamp hna k ?_⟩
  refine hfreq.mono fun n ⟨m, hm, hsh, hprox, J, hJ, hsum⟩ ↦ ⟨m, hm, hsh, hprox, J, hJ, ?_⟩
  have heq : ∑ i ∈ Finset.range n \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c i =
      ∑ i ∈ Finset.range n \ J,
        (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i) :=
    Finset.sum_congr rfl fun i _ ↦ foldRate_eq_div_weightTerm hna n i
  rwa [heq]

/-- Pointwise high-`Weight.term` criterion for `Ample c`: if infinitely often at shielded
proximity-drop returns `n`, outside at most `k` indices `J` every `i ∈ range n \ J` has
`(L ^ (2 ^ k) * n / 4) * (‖c_n‖ / ‖c_i‖) ^ 4 ≤ Weight.term c n i`, then `Ample c`. -/
public theorem ample_of_frequently_high_weightTerm_tail {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ k : ℕ,
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
        ∃ J : Finset ℕ, J.card ≤ k ∧
          ∀ i ∈ Finset.range n \ J,
            (L ^ (2 ^ k : ℕ) * (n : ℝ) / 4) * (‖critical n c‖ / ‖critical i c‖) ^ 4 ≤
              Weight.term c n i) →
      Ample c := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_high_weightTerm_sum hδ hB
  refine ⟨L, hL, fun {c} hna k hfreq ↦ hamp hna k ?_⟩
  have hLpos : 0 < L := by linarith
  refine hfreq.mono fun n ⟨m, hm, hsh, hprox, J, hJ, hpt⟩ ↦ ⟨m, hm, hsh, hprox, J, hJ, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hterm_le : ∀ i ∈ Finset.range n \ J,
      (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i) ≤
        1 / (L ^ (2 ^ k : ℕ) * (n : ℝ)) := by
    intro i hi
    have hw := weightTerm_pos_of_not_attracting hna n i
    have hpt_i := hpt i hi
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum_le : ∑ i ∈ Finset.range n \ J,
      (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i) ≤
      ((Finset.range n \ J).card : ℝ) * (1 / (L ^ (2 ^ k : ℕ) * (n : ℝ))) := by
    calc ∑ i ∈ Finset.range n \ J,
            (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i)
        ≤ ∑ _i ∈ Finset.range n \ J, (1 / (L ^ (2 ^ k : ℕ) * (n : ℝ))) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.range n \ J).card : ℝ) * (1 / (L ^ (2 ^ k : ℕ) * (n : ℝ))) := by
          simp
  have hcard : ((Finset.range n \ J).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  have hsum_n : ∑ i ∈ Finset.range n \ J,
      (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i) ≤
      (n : ℝ) * (1 / (L ^ (2 ^ k : ℕ) * (n : ℝ))) :=
    hsum_le.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hsum_n (by positivity : 0 ≤ L ^ (2 ^ k : ℕ))
  have hsimp : L ^ (2 ^ k : ℕ) * ((n : ℝ) * (1 / (L ^ (2 ^ k : ℕ) * (n : ℝ)))) = 1 := by
    field_simp [hn_pos.ne', (pow_pos hLpos _).ne']
  linarith

/-- Unconditional planar measure zero for `InfiniteReturns` parameters satisfying the
dual high-`Weight.term` tail criterion. -/
public theorem infiniteReturns_high_weightTerm_tail_null {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧
      volume {c : ℂ | InfiniteReturns c ∧ ∃ k : ℕ,
        ∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
          (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
          ∃ J : Finset ℕ, J.card ≤ k ∧
            ∀ i ∈ Finset.range n \ J,
              (L ^ (2 ^ k : ℕ) * (n : ℝ) / 4) * (‖critical n c‖ / ‖critical i c‖) ^ 4 ≤
                Weight.term c n i} = 0 := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_high_weightTerm_tail hδ hB
  refine ⟨L, hL, measure_mono_null ?_ infiniteReturns_ample_null⟩
  rintro c ⟨hinf, k, hfreq⟩
  exact ⟨hinf, hamp hinf.exceptional_mem.2 k hfreq⟩

/-! ### 3. Sharp contrapositive obstruction on `¬Ample c`: unboundedly many simultaneous
active fold returns with upper-bounded `Weight.term` -/

/-- Every non-ample parameter `c ∉ attracting` must have unboundedly many simultaneous active
fold returns (`k < I.card` for every `k`) along shielded proximity-drop scales, and after
deleting any `J` of size `≤ k` there remains an active index `i ∈ I \ J` with strictly
upper-bounded `Weight.term c n i`. -/
public theorem active_card_and_small_weightTerm_of_not_ample {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n →
        ∃ I : Finset ℕ, Active c n ((1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖) I ∧
          k < I.card ∧
          ∀ J : Finset ℕ, J.card ≤ k →
            ∃ i ∈ I \ J,
              1 < L ^ (2 ^ k : ℕ) * (I.card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) ∧
              Weight.term c n i <
                (L ^ (2 ^ k : ℕ) * (n : ℝ) / 4) * (‖critical n c‖ / ‖critical i c‖) ^ 4 := by
  obtain ⟨L, hL, hbur⟩ := FoldScale.burden hδ hB
  refine ⟨L, hL, fun {c} hna hnot k ↦ ?_⟩
  have hLpos : 0 < L := by linarith
  filter_upwards [hbur hna hnot k] with n hW
  intro m hsh hm hprox
  obtain ⟨I, hI, hsum⟩ := hW hsh hm hprox
  have hcard_gt : k < I.card := by
    by_contra hle
    push Not at hle
    have h0 := hsum I hle
    simp at h0
    linarith
  refine ⟨I, hI, hcard_gt, ?_⟩
  intro J hJ
  have hstrict := hsum J hJ
  have hne : (I \ J).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty, mul_zero] at hstrict
    linarith
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (I \ J)
    (fun j ↦ ‖critical n c‖ ^ 2 * FoldScale.rate c j) hne
  have hsum_le : ∑ j ∈ I \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c j ≤
      ((I \ J).card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) := by
    calc ∑ j ∈ I \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c j
        ≤ ∑ _j ∈ I \ J, (‖critical n c‖ ^ 2 * FoldScale.rate c i) := Finset.sum_le_sum hmax
      _ = ((I \ J).card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) := by simp
  have hcard_sdiff : ((I \ J).card : ℝ) ≤ (I.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hcard_n : (I.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card (active_subset_range hI)).trans (by simp)
  have hr_pos := foldRate_mul_sq_pos_of_not_attracting hna n i
  have hrate_gt : 1 < L ^ (2 ^ k : ℕ) * (I.card : ℝ) *
      (‖critical n c‖ ^ 2 * FoldScale.rate c i) := by
    have h1 : ∑ j ∈ I \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c j ≤
        (I.card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) :=
      hsum_le.trans (mul_le_mul_of_nonneg_right hcard_sdiff hr_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L ^ (2 ^ k : ℕ))
    linarith
  have hrate_gt_n : 1 < L ^ (2 ^ k : ℕ) * (n : ℝ) *
      (‖critical n c‖ ^ 2 * FoldScale.rate c i) := by
    have hle : L ^ (2 ^ k : ℕ) * (I.card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) ≤
        L ^ (2 ^ k : ℕ) * (n : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) := by
      have h1 : L ^ (2 ^ k : ℕ) * (I.card : ℝ) ≤ L ^ (2 ^ k : ℕ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_n (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hr_pos.le
    linarith
  refine ⟨i, hi, hrate_gt, ?_⟩
  rw [weightTerm_eq_div_foldRate hna n i]
  have hratio_pos : 0 < (‖critical n c‖ / ‖critical i c‖) ^ 4 := by
    have hcn : 0 < ‖critical n c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna n)
    have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
    positivity
  rw [div_lt_iff₀ (by positivity)]
  have h4 : (‖critical n c‖ / ‖critical i c‖) ^ 4 * 1 <
      (‖critical n c‖ / ‖critical i c‖) ^ 4 *
        (L ^ (2 ^ k : ℕ) * (n : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i)) :=
    mul_lt_mul_of_pos_left hrate_gt_n hratio_pos
  linarith

/-! ### 4. Slow-recurrence (`SubexponentialCumWeight`) exact zero density and finiteness
of `LowEnergyScale` -/

/-- Slow-recurrence condition on the cumulative critical-return weight: `cumWeight c N` grows
subexponentially in `N`. -/
@[expose] public def SubexponentialCumWeight (c : ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → ∀ᶠ N : ℕ in atTop, cumWeight c N ≤ b ^ N

/-- Quantitative logarithmic bound on the number of `(K, C)`-low-energy scales in `Icc 1 N`
directly from `cumWeight_ge_pow_mul_of_lowEnergy_finset`, requiring no `Scale`, no `c ∈ M`,
and no `2 * K < C`. -/
public theorem lowEnergy_card_mul_log_le {c : ℂ} (hc0 : c ≠ 0) {K C : ℝ}
    (hK : 0 < K) (hC : 0 < C) (N : ℕ) :
    (((Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)).card : ℝ) *
        Real.log (1 + C / K) ≤
      Real.log (cumWeight c (N + 1) * (2 * ‖c‖ ^ 3)) := by
  let S := (Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)
  have hgrow := cumWeight_ge_pow_mul_of_lowEnergy_finset (c := c) (N := N) (S := S) hK hC.le
    (Finset.filter_subset _ _) (fun n hn ↦ (Finset.mem_filter.mp hn).2)
  have hcw1 : cumWeight c 1 = (2 * ‖c‖ ^ 3)⁻¹ := cumWeight_one c
  have hc_pos : 0 < 2 * ‖c‖ ^ 3 := by
    have : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    positivity
  have hpow_le : (1 + C / K) ^ S.card ≤ cumWeight c (N + 1) * (2 * ‖c‖ ^ 3) := by
    rw [hcw1] at hgrow
    have hmul := mul_le_mul_of_nonneg_right hgrow hc_pos.le
    have hinv : (2 * ‖c‖ ^ 3)⁻¹ * (2 * ‖c‖ ^ 3) = 1 := inv_mul_cancel₀ hc_pos.ne'
    calc (1 + C / K) ^ S.card
        = (1 + C / K) ^ S.card * ((2 * ‖c‖ ^ 3)⁻¹ * (2 * ‖c‖ ^ 3)) := by rw [hinv, mul_one]
      _ = (1 + C / K) ^ S.card * (2 * ‖c‖ ^ 3)⁻¹ * (2 * ‖c‖ ^ 3) := by ring
      _ ≤ cumWeight c (N + 1) * (2 * ‖c‖ ^ 3) := hmul
  have hbase_pos : 0 < (1 + C / K) ^ S.card := by positivity
  have hlog := Real.log_le_log hbase_pos hpow_le
  rwa [Real.log_pow] at hlog

/-- If `cumWeight c` is uniformly bounded (e.g., summable reciprocal return weights), then
`{n | LowEnergyScale c K C n}` is **finite** for every `K > 0` and `C > 0`. -/
public theorem finite_lowEnergy_of_bounded_cumWeight {c : ℂ} (hc0 : c ≠ 0) {K C M₀ : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hM : ∀ N : ℕ, cumWeight c N ≤ M₀) :
    {n : ℕ | LowEnergyScale c K C n}.Finite := by
  have hbase_gt1 : 1 < 1 + C / K := by
    have : 0 < C / K := div_pos hC hK
    linarith
  have hlog_pos : 0 < Real.log (1 + C / K) := Real.log_pos hbase_gt1
  have hc_pos : 0 < 2 * ‖c‖ ^ 3 := by
    have : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    positivity
  have hcard_bd : ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)).card : ℝ) ≤
        Real.log (M₀ * (2 * ‖c‖ ^ 3)) / Real.log (1 + C / K) := by
    intro N
    have h1 := lowEnergy_card_mul_log_le hc0 hK hC N
    have hcw_pos : 0 < cumWeight c (N + 1) * (2 * ‖c‖ ^ 3) := by
      have hcw1_pos : 0 < cumWeight c 1 := by rw [cumWeight_one]; positivity
      have hle : cumWeight c 1 ≤ cumWeight c (N + 1) := cumWeight_mono c (Nat.le_add_left 1 N)
      have : 0 < cumWeight c (N + 1) := hcw1_pos.trans_le hle
      positivity
    have h2 : Real.log (cumWeight c (N + 1) * (2 * ‖c‖ ^ 3)) ≤ Real.log (M₀ * (2 * ‖c‖ ^ 3)) :=
      Real.log_le_log hcw_pos (mul_le_mul_of_nonneg_right (hM (N + 1)) hc_pos.le)
    rw [le_div_iff₀ hlog_pos]
    exact h1.trans h2
  set B_nat : ℕ := Nat.ceil (Real.log (M₀ * (2 * ‖c‖ ^ 3)) / Real.log (1 + C / K)) + 1
  by_contra hinf
  have hinf1 : ({n : ℕ | 1 ≤ n ∧ LowEnergyScale c K C n}).Infinite := by
    have hsub : {n : ℕ | LowEnergyScale c K C n} \ {0} ⊆
        {n : ℕ | 1 ≤ n ∧ LowEnergyScale c K C n} := by
      intro n hn
      exact ⟨Nat.pos_of_ne_zero hn.2, hn.1⟩
    exact (Set.Infinite.sdiff hinf (Set.finite_singleton 0)).mono hsub
  obtain ⟨S, hS_sub, hS_card⟩ := hinf1.exists_subset_card_eq B_nat
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let N := S.max' hne
  have hS_in : S ⊆ (Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n) := by
    intro n hn
    have hmem := hS_sub hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmem.1, Finset.le_max' S n hn⟩, hmem.2⟩
  have hle_nat : B_nat ≤ ((Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)).card := by
    rw [← hS_card]
    exact Finset.card_le_card hS_in
  have hle_real : (B_nat : ℝ) ≤ Real.log (M₀ * (2 * ‖c‖ ^ 3)) / Real.log (1 + C / K) :=
    (Nat.cast_le.mpr hle_nat).trans (hcard_bd N)
  have hceil : Real.log (M₀ * (2 * ‖c‖ ^ 3)) / Real.log (1 + C / K) ≤
      (Nat.ceil (Real.log (M₀ * (2 * ‖c‖ ^ 3)) / Real.log (1 + C / K)) : ℝ) :=
    Nat.le_ceil _
  have hB_cast : (B_nat : ℝ) =
      (Nat.ceil (Real.log (M₀ * (2 * ‖c‖ ^ 3)) / Real.log (1 + C / K)) : ℝ) + 1 := by
    simp [B_nat]
  linarith

/-- For ANY `c ≠ 0` with `SubexponentialCumWeight c` (slow recurrence), `{n | LowEnergyScale c K C n}`
has **exact natural density `0`** for ALL `K > 0` and ALL `C > 0` — without `c ∈ M`, `Scale`,
`2 * K < C`, `Subexponential`, `SubexponentialDyn`, or `Contacts.Deep`. -/
public theorem lowEnergy_density_zero_of_subexponentialCumWeight {c : ℂ} (hc0 : c ≠ 0)
    (hsub : SubexponentialCumWeight c) {K C α : ℝ} (hK : 0 < K) (hC : 0 < C) (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop,
      (((Finset.range N).filter (fun n ↦ LowEnergyScale c K C n)).card : ℝ) < α * (N : ℝ) := by
  have hbase_gt1 : 1 < 1 + C / K := by
    have : 0 < C / K := div_pos hC hK
    linarith
  have hlog_pos : 0 < Real.log (1 + C / K) := Real.log_pos hbase_gt1
  have hc_pos : 0 < 2 * ‖c‖ ^ 3 := by
    have : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    positivity
  set b : ℝ := Real.exp (α * Real.log (1 + C / K) / 4)
  have hb_gt1 : 1 < b := by
    rw [Real.one_lt_exp_iff]
    positivity
  have hlogb : Real.log b = α * Real.log (1 + C / K) / 4 := Real.log_exp _
  have hev_cw := hsub b hb_gt1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_cw
  set D : ℝ := 1 + |Real.log (2 * ‖c‖ ^ 3)| / Real.log (1 + C / K) + α / 4
  have hD_pos : 0 < D := by positivity
  refine Filter.eventually_atTop.mpr ⟨max (N₀ + 1) (Nat.ceil (2 * D / α) + 1), ?_⟩
  intro N hN
  have hN_geN0 : N₀ ≤ N + 1 := by omega
  have hcw_le : cumWeight c (N + 1) ≤ b ^ (N + 1) := hN₀ (N + 1) hN_geN0
  have hcw_pos : 0 < cumWeight c (N + 1) := by
    have hcw1_pos : 0 < cumWeight c 1 := by rw [cumWeight_one]; positivity
    exact hcw1_pos.trans_le (cumWeight_mono c (Nat.le_add_left 1 N))
  have hlog_step := lowEnergy_card_mul_log_le hc0 hK hC N
  have hlog_cw : Real.log (cumWeight c (N + 1) * (2 * ‖c‖ ^ 3)) ≤
      ((N + 1 : ℕ) : ℝ) * Real.log b + Real.log (2 * ‖c‖ ^ 3) := by
    rw [Real.log_mul hcw_pos.ne' hc_pos.ne']
    have h1 : Real.log (cumWeight c (N + 1)) ≤ Real.log (b ^ (N + 1)) :=
      Real.log_le_log hcw_pos hcw_le
    rw [Real.log_pow] at h1
    linarith
  have hcard_Icc : (((Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)).card : ℝ) ≤
      ((N : ℝ) + 1) * (α / 4) + Real.log (2 * ‖c‖ ^ 3) / Real.log (1 + C / K) := by
    have hcomb : (((Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)).card : ℝ) *
        Real.log (1 + C / K) ≤
        ((N : ℝ) + 1) * (α * Real.log (1 + C / K) / 4) + Real.log (2 * ‖c‖ ^ 3) := by
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast, hlogb] at hlog_cw
      exact hlog_step.trans hlog_cw
    rw [← le_div_iff₀ hlog_pos] at hcomb
    calc (((Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)).card : ℝ)
        ≤ (((N : ℝ) + 1) * (α * Real.log (1 + C / K) / 4) + Real.log (2 * ‖c‖ ^ 3)) /
            Real.log (1 + C / K) := hcomb
      _ = ((N : ℝ) + 1) * (α / 4) + Real.log (2 * ‖c‖ ^ 3) / Real.log (1 + C / K) := by
          rw [add_div, show ((N : ℝ) + 1) * (α * Real.log (1 + C / K) / 4) =
            (((N : ℝ) + 1) * (α / 4)) * Real.log (1 + C / K) by ring,
            mul_div_cancel_right₀ _ hlog_pos.ne']
  have hrange_le : ((Finset.range N).filter (fun n ↦ LowEnergyScale c K C n)).card ≤
      ((Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)).card + 1 := by
    have hsub_fin : (Finset.range N).filter (fun n ↦ LowEnergyScale c K C n) ⊆
        insert 0 ((Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hr, hlow⟩
      by_cases h0 : n = 0
      · subst h0; exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, (Finset.mem_range.mp hr).le⟩, hlow⟩)
    exact (Finset.card_le_card hsub_fin).trans (Finset.card_insert_le _ _)
  have hrange_real : (((Finset.range N).filter (fun n ↦ LowEnergyScale c K C n)).card : ℝ) ≤
      (α / 4) * (N : ℝ) + D := by
    have h1 : (((Finset.range N).filter (fun n ↦ LowEnergyScale c K C n)).card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n ↦ LowEnergyScale c K C n)).card : ℝ) + 1 := by
      exact_mod_cast hrange_le
    have habs : Real.log (2 * ‖c‖ ^ 3) / Real.log (1 + C / K) ≤
        |Real.log (2 * ‖c‖ ^ 3)| / Real.log (1 + C / K) :=
      div_le_div_of_nonneg_right (le_abs_self _) hlog_pos.le
    dsimp only [D]
    linarith
  have hN_big : 2 * D / α < (N : ℝ) := by
    have h1 : Nat.ceil (2 * D / α) + 1 ≤ N := (le_max_right _ _).trans hN
    have h2 : (Nat.ceil (2 * D / α) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    have h3 : 2 * D / α ≤ (Nat.ceil (2 * D / α) : ℝ) := Nat.le_ceil _
    linarith
  have hD_lt : D < (α / 2) * (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hN_big hα
    have hsimp : α * (2 * D / α) = 2 * D := by field_simp [hα.ne']
    linarith
  linarith

/-- Sufficient criterion for `SubexponentialCumWeight`: if the individual reciprocal return weights
`(‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖)⁻¹` grow subexponentially, then so does `cumWeight c N`. -/
public theorem subexponentialCumWeight_of_subexponential_terms {c : ℂ}
    (hterm : ∀ b : ℝ, 1 < b →
      ∀ᶠ i : ℕ in atTop, (‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖)⁻¹ ≤ b ^ i) :
    SubexponentialCumWeight c := by
  intro b hb
  set b' : ℝ := Real.sqrt b
  have hb'_gt1 : 1 < b' := by
    have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) hb
  have hb'_pos : 0 < b' := by linarith
  have hb'_sq : b' ^ 2 = b := Real.sq_sqrt (by linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hterm b' hb'_gt1)
  set C₀ : ℝ := cumWeight c N₀
  have hgeom_denom : 0 < b' - 1 := by linarith
  set M₁ : ℝ := C₀ + 1 / (b' - 1) + 1
  have htend : Tendsto (fun N : ℕ ↦ b' ^ N) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb'_gt1
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop M₁)
  refine Filter.eventually_atTop.mpr ⟨max N₀ N₁, fun N hN ↦ ?_⟩
  have hN0_le : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1_le : N₁ ≤ N := (le_max_right _ _).trans hN
  have hsplit : cumWeight c N = cumWeight c N₀ +
      ∑ i ∈ Finset.Ico N₀ N, (‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖)⁻¹ := by
    unfold cumWeight
    rw [← Finset.sum_range_add_sum_Ico _ hN0_le]
  have htail : ∑ i ∈ Finset.Ico N₀ N, (‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖)⁻¹ ≤
      ∑ i ∈ Finset.range N, b' ^ i := by
    calc ∑ i ∈ Finset.Ico N₀ N, (‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖)⁻¹
        ≤ ∑ i ∈ Finset.Ico N₀ N, b' ^ i :=
          Finset.sum_le_sum fun i hi ↦ hN₀ i (Finset.mem_Ico.mp hi).1
      _ ≤ ∑ i ∈ Finset.range N, b' ^ i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
            (fun i _ _ ↦ by positivity)
  have hgeom : ∑ i ∈ Finset.range N, b' ^ i ≤ b' ^ N / (b' - 1) := by
    rw [geom_sum_eq hb'_gt1.ne']
    rw [div_le_div_iff_of_pos_right hgeom_denom]
    linarith
  have hpow_ge1 : 1 ≤ b' ^ N := one_le_pow₀ hb'_gt1.le
  have hbound : cumWeight c N ≤ M₁ * b' ^ N := by
    dsimp only [M₁, C₀]
    calc cumWeight c N
        = cumWeight c N₀ + ∑ i ∈ Finset.Ico N₀ N, (‖critical i c‖ ^ 2 * ‖dyn c (i + 1)‖)⁻¹ :=
          hsplit
      _ ≤ cumWeight c N₀ + b' ^ N / (b' - 1) := add_le_add le_rfl (htail.trans hgeom)
      _ ≤ cumWeight c N₀ * b' ^ N + (1 / (b' - 1)) * b' ^ N + 1 * b' ^ N := by
          have h1 : cumWeight c N₀ ≤ cumWeight c N₀ * b' ^ N :=
            le_mul_of_one_le_right (cumWeight_nonneg c N₀) hpow_ge1
          have h2 : b' ^ N / (b' - 1) = (1 / (b' - 1)) * b' ^ N := by ring
          linarith [show (0 : ℝ) ≤ 1 * b' ^ N by positivity]
      _ = (cumWeight c N₀ + 1 / (b' - 1) + 1) * b' ^ N := by ring
  have hM1_le : M₁ ≤ b' ^ N := hN₁ N hN1_le
  calc cumWeight c N
      ≤ M₁ * b' ^ N := hbound
    _ ≤ b' ^ N * b' ^ N := mul_le_mul_of_nonneg_right hM1_le (by positivity)
    _ = (b' ^ 2) ^ N := by rw [← mul_pow, sq]
    _ = b ^ N := by rw [hb'_sq]

end
end MandelbrotArea.Periods
