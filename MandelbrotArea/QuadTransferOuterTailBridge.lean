module

public import MandelbrotArea.QuadTransferSweepSplitBridge
public import MandelbrotArea.QuadTransferFoldDuality
public import MandelbrotArea.RimReturnGapTimeRates
public import MandelbrotArea.RimReturnGapTimeNeighbors
public import MandelbrotArea.RimReturnGapLocalCoverage
public import MandelbrotArea.RescaleRetreatLow
public import MandelbrotArea.RescaleRetreatEscape
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer-Tail Fold-Rate Floors, `¬Early` Ball Caps, Unbounded Small-`dyn` Energy Explosion, and Retreat-to-Branch-(a) Forcing

This module advances both branches of the Pass 17–18 `Span.shielded_samples` dichotomy toward
closing `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`:

1. **Branch (a) outer-tail fold-rate floor & threshold duality** (Target A):
   - Combining Pass 18's uniform `C`-ball cardinality cap `S.card ≤ M` with Pass 13's
     `Active`-free finite-resonance criterion (`ample_of_frequently_finite_resonant_foldRate`),
     any `InfiniteReturns c` parameter with `¬Ample c` must carry a uniform positive outer-tail
     fold-rate burden `1 < L ^ (2 ^ M) * ∑ i ∈ Sout, ‖critical k c‖ ^ 2 * FoldScale.rate c i`
     at every large shielded proximity-drop Branch (a) scale `k`, forcing the cumulative outer
     fold rate `∑ i ∈ Sout, FoldScale.rate c i` to explode at least like `‖critical k c‖ ^ (-2)`.
   - Any parameter violating this floor infinitely often is `Ample c`, giving a new planar
     zero-area criterion.
   - Splitting `Sout` at any `Weight.term` threshold `τ > 0` isolates super-linear outer
     `Weight.energy` into tiny-derivative returns `‖dyn c (i + 1)‖ < 1 / (C ^ 2 * τ)` whose
     individual fold-rate burden is strictly `< 1 / (4 * C ^ 4 * τ)`.

2. **`Local.Scaled`-free and `δ₀`-free `C`-ball cap & late-window `Weight.term` floor**
   (Target A via `TimeNeighbors.low` + `TimeRates.terminal_speed`):
   - At any `Shielded c k B` scale with `¬TimeGap.Early c k q (16 * C)` (`0 < q`, `1 ≤ C`),
     `TimeNeighbors.low` supplies the uniform derivative floor `1 / (4096 * q ^ 3) ≤ ‖dyn c (i + 1)‖`
     on the `C`-ball `S`, yielding the full `C`-ball cardinality cap, inner-ball exclusion,
     `Weight.energy` cap, and outer-tail fold-rate zero-area criterion without `Local.Scaled`
     or `δ₀ ≤ ‖dyn c (k + 1)‖`.
   - At any `¬TimeGap.Early c k m 2` scale, `TimeRates.terminal_speed` + exact algebraic duality
     force `(‖critical k c‖ / ‖critical i c‖) ^ 4 / 2 ≤ ‖dyn c (k + 1)‖ * Weight.term c k i` for
     every late-window index `i < k` with `m * (k - i) < k + 1`.

3. **Unconditional `Shielded`-free unbounded `‖dyn c (n + 1)‖ * Weight.term` explosion**
   (Target B via `Local.relative`):
   - Upgrading Pass 18's single-constant `Shielded` floor `δ / T ^ 2 ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`,
     for every `c ∈ exceptional` with `¬Ample c` and every `M > 0`, `ε > 0`, `R > 0`, there exists
     `δ > 0` such that eventually whenever `‖dyn c (n + 1)‖ ≤ δ` and `ε ≤ Contacts.gain c n`,
     there is `m < n` in the tight shell `‖critical m c‖ ^ 2 ≤ (1 + R) * ‖critical n c‖ ^ 2` with
     `M < ‖dyn c (n + 1)‖ * Weight.term c n m ≤ ‖dyn c (n + 1)‖ * Weight.energy c n` (no `Shielded`
     hypothesis needed).
   - Contrapositively, `‖dyn c (n + 1)‖ * Weight.energy c n ≤ M` along small-`dyn` scales forces
     `Contacts.gain c n → 0`, and frequent fixed-gain bounded-`‖dyn‖ * Weight.energy` small-`dyn`
     scales force `Ample c` (zero Lebesgue measure).

4. **`RescaleRetreat` (`¬Wall` / `Crowd.Bounded`) → Branch (a) forcing** (Target B → Target A):
   - By `RescaleRetreatLow.small` and `RescaleRetreatEscape.escape`, at any `Shielded c k B` scale
     where `¬Wall c k k B A₀ ε` or `Crowd.Bounded c k k 8 M₀`, the derivative `‖dyn c (k + 1)‖`
     is automatically bounded below by `K > 0`, triggering the full Branch (a) `C`-ball cap and
     outer-tail decomposition whenever `Local.Scaled c (k + 1) A K₁` holds.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real BigOperators Classical

namespace MandelbrotArea.Periods

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open MandelbrotArea.Schottky
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.FoldScale
open MandelbrotArea.Univalent

/-! ### 1. Branch (a) outer-tail fold-rate floor, zero-area criterion, and threshold duality -/

private lemma range_sdiff_ball_eq_outer (c : ℂ) (k : ℕ) (C : ℝ) :
    Finset.range k \ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖) =
      (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and, not_le]
  constructor
  · rintro ⟨hi, hnot⟩
    exact ⟨hi, hnot hi⟩
  · rintro ⟨hi, hgt⟩
    exact ⟨hi, fun _ ↦ hgt⟩

/-- Branch (a) outer-tail fold-rate criterion for `Ample c`: if `c` has `InfiniteReturns c` and
infinitely often at shielded proximity-drop Branch (a) scales `k` the outer-tail fold-rate sum
`∑ i ∈ Sout, ‖critical k c‖ ^ 2 * FoldScale.rate c i` is at most `L ^ (-(2 ^ M))`, then
`Ample c`. -/
public theorem ample_of_frequently_branch_a_small_outer_tail_foldRate {δ B C A δ₀ : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hδ₀ : 0 < δ₀) :
    ∃ (L : ℝ) (M : ℕ), 1 ≤ L ∧ ∀ {c : ℂ}, InfiniteReturns c →
      (∃ᶠ k : ℕ in atTop, ∃ m ≤ k, ∃ K : ℝ,
        Shielded c k B ∧
        (1 + δ) * proximity c (k + 1 + m) ≤ proximity c k ∧
        Local.Scaled c (k + 1) A K ∧
        δ₀ ≤ ‖dyn c (k + 1)‖ ∧
        C ^ 2 + 1 ≤ K * δ₀ ∧
        L ^ (2 ^ M : ℕ) *
          ∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
            ‖critical k c‖ ^ 2 * FoldScale.rate c i ≤ 1) →
      Ample c := by
  obtain ⟨M, A', _, hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hδ₀
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_finite_resonant_foldRate hδ hB
  refine ⟨L, M, hL, fun {c} hinf hfreq ↦ ?_⟩
  apply hamp hinf.exceptional_mem.2 M
  refine hfreq.mono fun k ⟨m, hm, K, hsh, hprox, hsc, hdyn, hK, hsum⟩ ↦ ?_
  have hS := hcap hinf hsh hsc hdyn hK
  refine ⟨m, hm, hsh, hprox,
    (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖), hS.1, ?_⟩
  rwa [range_sdiff_ball_eq_outer]

/-- Unconditional planar measure zero for `InfiniteReturns` parameters satisfying the Branch (a)
outer-tail small fold-rate criterion. -/
public theorem infiniteReturns_branch_a_small_outer_tail_foldRate_null {δ B C A δ₀ : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hδ₀ : 0 < δ₀) :
    ∃ (L : ℝ) (M : ℕ), 1 ≤ L ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ k : ℕ in atTop, ∃ m ≤ k, ∃ K : ℝ,
          Shielded c k B ∧
          (1 + δ) * proximity c (k + 1 + m) ≤ proximity c k ∧
          Local.Scaled c (k + 1) A K ∧
          δ₀ ≤ ‖dyn c (k + 1)‖ ∧
          C ^ 2 + 1 ≤ K * δ₀ ∧
          L ^ (2 ^ M : ℕ) *
            ∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
              ‖critical k c‖ ^ 2 * FoldScale.rate c i ≤ 1} = 0 := by
  obtain ⟨L, M, hL, hamp⟩ :=
    ample_of_frequently_branch_a_small_outer_tail_foldRate hδ hB hC hA hδ₀
  refine ⟨L, M, hL, measure_mono_null ?_ infiniteReturns_ample_null⟩
  rintro c ⟨hinf, hfreq⟩
  exact ⟨hinf, hamp hinf hfreq⟩

/-- Branch (a) outer-tail fold-rate floor on `¬Ample c`: eventually at every shielded
proximity-drop Branch (a) scale `k`, the outer-tail fold-rate burden strictly exceeds
`L ^ (-(2 ^ M))`, forcing the cumulative outer fold rate `∑ i ∈ Sout, FoldScale.rate c i`
to exceed `1 / (L ^ (2 ^ M) * ‖critical k c‖ ^ 2)`. -/
public theorem outer_tail_foldRate_floor_of_branch_a_not_ample {δ B C A δ₀ : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hδ₀ : 0 < δ₀) :
    ∃ (L : ℝ) (M : ℕ), 1 ≤ L ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ k : ℕ in atTop, ∀ m ≤ k, ∀ K : ℝ,
        Shielded c k B →
        (1 + δ) * proximity c (k + 1 + m) ≤ proximity c k →
        Local.Scaled c (k + 1) A K →
        δ₀ ≤ ‖dyn c (k + 1)‖ →
        C ^ 2 + 1 ≤ K * δ₀ →
        let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
        1 < L ^ (2 ^ M : ℕ) * ∑ i ∈ Sout, ‖critical k c‖ ^ 2 * FoldScale.rate c i ∧
        1 / (L ^ (2 ^ M : ℕ) * ‖critical k c‖ ^ 2) < ∑ i ∈ Sout, FoldScale.rate c i := by
  obtain ⟨L, M, hL, hamp⟩ :=
    ample_of_frequently_branch_a_small_outer_tail_foldRate hδ hB hC hA hδ₀
  refine ⟨L, M, hL, fun {c} hinf hna ↦ ?_⟩
  have hnot : ¬(∃ᶠ k : ℕ in atTop, ∃ m ≤ k, ∃ K : ℝ,
      Shielded c k B ∧
      (1 + δ) * proximity c (k + 1 + m) ≤ proximity c k ∧
      Local.Scaled c (k + 1) A K ∧
      δ₀ ≤ ‖dyn c (k + 1)‖ ∧
      C ^ 2 + 1 ≤ K * δ₀ ∧
      L ^ (2 ^ M : ℕ) *
        ∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
          ‖critical k c‖ ^ 2 * FoldScale.rate c i ≤ 1) :=
    fun hfreq ↦ hna (hamp hinf hfreq)
  rw [Filter.not_frequently] at hnot
  refine hnot.mono fun k hk m hm K hsh hprox hsc hdyn hK ↦ ?_
  push Not at hk
  have h1 : 1 < L ^ (2 ^ M : ℕ) *
      ∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
        ‖critical k c‖ ^ 2 * FoldScale.rate c i :=
    hk m hm K hsh hprox hsc hdyn hK
  have hck : 0 < ‖critical k c‖ := norm_pos_iff.mpr (LocalSize.no_zero hinf.exceptional_mem.2 k)
  have hLpos : 0 < L ^ (2 ^ M : ℕ) := by positivity
  have hfact : ∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
      ‖critical k c‖ ^ 2 * FoldScale.rate c i =
      ‖critical k c‖ ^ 2 *
        ∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
          FoldScale.rate c i := by
    rw [Finset.mul_sum]
  refine ⟨h1, ?_⟩
  rw [hfact] at h1
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Outer-tail threshold duality decomposition: for any `c ∉ attracting`, `C ≥ 1`, and `τ > 0`,
splitting the outer tail `Sout = {i < k | C * ‖c_k‖ < ‖c_i‖}` at `Weight.term c k i > τ`
isolates super-linear outer `Weight.energy` into tiny-derivative returns
`‖dyn c (i + 1)‖ < 1 / (C ^ 2 * τ)` whose fold-rate burden is strictly `< 1 / (4 * C ^ 4 * τ)`. -/
public theorem outer_tail_threshold_duality_split {c : ℂ} (hna : c ∉ attracting)
    (k : ℕ) {C τ : ℝ} (hC : 1 ≤ C) (hτ : 0 < τ) :
    let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
    let Shi := Sout.filter (fun i ↦ τ < Weight.term c k i)
    let Slo := Sout.filter (fun i ↦ Weight.term c k i ≤ τ)
    (∑ i ∈ Sout, Weight.term c k i) =
      (∑ i ∈ Shi, Weight.term c k i) + (∑ i ∈ Slo, Weight.term c k i) ∧
    (∑ i ∈ Slo, Weight.term c k i) ≤ (k : ℝ) * τ ∧
    (∀ i ∈ Shi,
      ‖dyn c (i + 1)‖ < 1 / (C ^ 2 * τ) ∧
      ‖critical k c‖ ^ 2 * FoldScale.rate c i < 1 / (4 * C ^ 4 * τ)) := by
  intro Sout Shi Slo
  have hpart : (∑ i ∈ Sout, Weight.term c k i) =
      (∑ i ∈ Shi, Weight.term c k i) + (∑ i ∈ Slo, Weight.term c k i) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Sout
      (fun i ↦ τ < Weight.term c k i) (fun i ↦ Weight.term c k i)).symm
    have h2 : Sout.filter (fun i ↦ ¬(τ < Weight.term c k i)) = Slo := by
      ext i; simp [Slo, not_lt]
    rwa [h2] at h1
  have hlo : (∑ i ∈ Slo, Weight.term c k i) ≤ (k : ℝ) * τ := by
    have h1 : (∑ i ∈ Slo, Weight.term c k i) ≤ (Slo.card : ℝ) * τ := by
      calc ∑ i ∈ Slo, Weight.term c k i
          ≤ ∑ _i ∈ Slo, τ := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = (Slo.card : ℝ) * τ := by simp
    have hcard : (Slo.card : ℝ) ≤ (k : ℝ) := by
      have hs : Slo ⊆ Finset.range k :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      exact_mod_cast (Finset.card_le_card hs).trans (by simp)
    exact h1.trans (mul_le_mul_of_nonneg_right hcard hτ.le)
  have hhi : ∀ i ∈ Shi,
      ‖dyn c (i + 1)‖ < 1 / (C ^ 2 * τ) ∧
      ‖critical k c‖ ^ 2 * FoldScale.rate c i < 1 / (4 * C ^ 4 * τ) := by
    intro i hi
    have hi_out : i ∈ Sout := (Finset.mem_filter.mp hi).1
    have hgt_τ : τ < Weight.term c k i := (Finset.mem_filter.mp hi).2
    have hgt_C : C * ‖critical k c‖ < ‖critical i c‖ := (Finset.mem_filter.mp hi_out).2
    have hck : 0 < ‖critical k c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna k)
    have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
    have hdi : 0 < ‖dyn c (i + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (i + 1))
    have hCpos : 0 < C := by linarith
    have hratio : ‖critical k c‖ / ‖critical i c‖ < 1 / C := by
      rw [div_lt_div_iff₀ hci hCpos]
      nlinarith
    have hratio_sq : (‖critical k c‖ / ‖critical i c‖) ^ 2 < 1 / C ^ 2 := by
      have h1 := pow_lt_pow_left₀ hratio (by positivity) (by norm_num : 2 ≠ 0)
      simpa [one_div, inv_pow] using h1
    have hratio_4 : (‖critical k c‖ / ‖critical i c‖) ^ 4 < 1 / C ^ 4 := by
      have h1 := pow_lt_pow_left₀ hratio (by positivity) (by norm_num : 4 ≠ 0)
      simpa [one_div, inv_pow] using h1
    have hdyn_lt : ‖dyn c (i + 1)‖ < 1 / (C ^ 2 * τ) := by
      have hterm_lt : Weight.term c k i < (1 / C ^ 2) / ‖dyn c (i + 1)‖ := by
        unfold Weight.term
        exact div_lt_div_of_pos_right hratio_sq hdi
      have hτ_lt : τ < (1 / C ^ 2) / ‖dyn c (i + 1)‖ := hgt_τ.trans hterm_lt
      have hmul : τ * ‖dyn c (i + 1)‖ < 1 / C ^ 2 := (lt_div_iff₀ hdi).mp hτ_lt
      rw [lt_div_iff₀ (by positivity)]
      have hC2 : 0 < C ^ 2 := by positivity
      have hmul2 := (lt_div_iff₀ hC2).mp hmul
      linarith
    have hrate_lt : ‖critical k c‖ ^ 2 * FoldScale.rate c i < 1 / (4 * C ^ 4 * τ) := by
      rw [foldRate_eq_div_weightTerm hna k i]
      have hw : 0 < Weight.term c k i := weightTerm_pos_of_not_attracting hna k i
      have h1 : (‖critical k c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c k i) <
          (1 / C ^ 4) / (4 * τ) := by
        calc (‖critical k c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c k i)
            < (1 / C ^ 4) / (4 * Weight.term c k i) :=
              div_lt_div_of_pos_right hratio_4 (by positivity)
          _ ≤ (1 / C ^ 4) / (4 * τ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have heq : (1 / C ^ 4) / (4 * τ) = 1 / (4 * C ^ 4 * τ) := by field_simp
      rwa [heq] at h1
    exact ⟨hdyn_lt, hrate_lt⟩
  exact ⟨hpart, hlo, hhi⟩

/-! ### 2. `Local.Scaled`-free and `δ₀`-free `C`-ball cap and late-window floor via `TimeGap` -/

/-- `Local.Scaled`-free and `δ₀`-free `C`-ball decomposition: at any `Shielded c k B` scale
satisfying `¬TimeGap.Early c k q (16 * C)` (`0 < q`, `1 ≤ C`), `TimeNeighbors.low` yields the
uniform derivative floor `1 / (4096 * q ^ 3) ≤ ‖dyn c (i + 1)‖` on the `C`-ball `S`, giving
a uniform `k`-independent cardinality cap `S.card ≤ M`, inner-ball exclusion, and `Weight.energy`
cap without `Local.Scaled` or `δ₀ ≤ ‖dyn c (k + 1)‖`. -/
public theorem shielded_not_early_ball_card_and_energy_cap {B C : ℝ} {q : ℕ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hq : 0 < q) :
    ∃ (M : ℕ) (A' : ℝ), 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ},
      InfiniteReturns c → Shielded c k B → ¬TimeGap.Early c k q (16 * C) →
      let γ : ℝ := 1 / (4096 * (q : ℝ) ^ 3)
      let S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
      let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
      S.card ≤ M ∧
      (∀ i ∈ S,
        γ ≤ ‖dyn c (i + 1)‖ ∧
        Real.sqrt (γ / (4 * A')) * ‖critical k c‖ ≤ ‖critical i c‖ ∧
        Weight.term c k i ≤ 4 * A' / γ ^ 2) ∧
      (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A' / γ ^ 2) ∧
      Weight.energy c k = (∑ i ∈ S, Weight.term c k i) + (∑ i ∈ Sout, Weight.term c k i) := by
  let γ : ℝ := 1 / (4096 * (q : ℝ) ^ 3)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨M, hcount⟩ := RigidReturn.Sweep.count hB hC hγ
  obtain ⟨A', hA', hpin⟩ := inner_ball_and_weightTerm_cap_of_shielded_dyn_floor hB
  refine ⟨M, A', hA', fun {c k} hinf hsh hne ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hdyn_S : ∀ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
      γ ≤ ‖dyn c (i + 1)‖ := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hci : ‖critical i c‖ ≤ C * ‖critical k c‖ := (Finset.mem_filter.mp hi).2
    by_contra! hlt
    have hmul : 4096 * (q : ℝ) ^ 3 * ‖dyn c (i + 1)‖ < 1 := by
      have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4096 * (q : ℝ) ^ 3)).mp hlt
      linarith
    exact hne (TimeGap.low hna hik.le hci hq hmul)
  have hcard : ((Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)).card ≤ M := by
    apply hcount hinf hsh
    intro i hi
    exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le,
      (Finset.mem_filter.mp hi).2, hdyn_S i hi⟩
  have hpt : ∀ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
      γ ≤ ‖dyn c (i + 1)‖ ∧
      Real.sqrt (γ / (4 * A')) * ‖critical k c‖ ≤ ‖critical i c‖ ∧
      Weight.term c k i ≤ 4 * A' / γ ^ 2 := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hdi := hdyn_S i hi
    obtain ⟨hsq, hcap⟩ := hpin hna hsh hik hγ hdi
    exact ⟨hdi, hsq, hcap⟩
  have hsum_cap :
      (∑ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
        Weight.term c k i) ≤ (M : ℝ) * (4 * A' / γ ^ 2) := by
    calc ∑ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
            Weight.term c k i
        ≤ ∑ _i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
            (4 * A' / γ ^ 2) :=
          Finset.sum_le_sum fun i hi ↦ (hpt i hi).2.2
      _ = (((Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)).card : ℝ) *
            (4 * A' / γ ^ 2) := by simp
      _ ≤ (M : ℝ) * (4 * A' / γ ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hsplit : Weight.energy c k =
      (∑ i ∈ (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖),
        Weight.term c k i) +
      (∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
        Weight.term c k i) := by
    unfold Weight.energy
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range k)
      (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖) (fun i ↦ Weight.term c k i)).symm
    have h2 : (Finset.range k).filter (fun i ↦ ¬(‖critical i c‖ ≤ C * ‖critical k c‖)) =
        (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖) := by
      ext i; simp [not_le]
    rwa [h2] at h1
  exact ⟨hcard, hpt, hsum_cap, hsplit⟩

/-- `Local.Scaled`-free and `δ₀`-free outer-tail fold-rate zero-area criterion via `¬Early`. -/
public theorem infiniteReturns_not_early_small_outer_tail_foldRate_null {δ B C : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hB : 1 ≤ B) (hC : 1 ≤ C) (hq : 0 < q) :
    ∃ (L : ℝ) (M : ℕ), 1 ≤ L ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ k : ℕ in atTop, ∃ m ≤ k,
          Shielded c k B ∧
          (1 + δ) * proximity c (k + 1 + m) ≤ proximity c k ∧
          ¬TimeGap.Early c k q (16 * C) ∧
          L ^ (2 ^ M : ℕ) *
            ∑ i ∈ (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖),
              ‖critical k c‖ ^ 2 * FoldScale.rate c i ≤ 1} = 0 := by
  obtain ⟨M, _, _, hcap⟩ := shielded_not_early_ball_card_and_energy_cap hB hC hq
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_finite_resonant_foldRate hδ hB
  refine ⟨L, M, hL, measure_mono_null ?_ infiniteReturns_ample_null⟩
  rintro c ⟨hinf, hfreq⟩
  refine ⟨hinf, hamp hinf.exceptional_mem.2 M ?_⟩
  refine hfreq.mono fun k ⟨m, hm, hsh, hprox, hne, hsum⟩ ↦ ?_
  have hS := hcap hinf hsh hne
  refine ⟨m, hm, hsh, hprox,
    (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖), hS.1, ?_⟩
  rwa [range_sdiff_ball_eq_outer]

/-- Late-window `Weight.term` floor from `¬TimeGap.Early c k m 2`: via `TimeGap.terminal_speed`
and exact algebraic duality, every `i < k` with `m * (k - i) < k + 1` satisfies
`‖critical k c‖ ^ 2 * FoldScale.rate c i ≤ ‖dyn c (k + 1)‖ / 2` and
`(‖critical k c‖ / ‖critical i c‖) ^ 4 / 2 ≤ ‖dyn c (k + 1)‖ * Weight.term c k i`. -/
public theorem late_window_dyn_mul_weightTerm_floor_of_not_early {c : ℂ} (hna : c ∉ attracting)
    {k m i : ℕ} (hne : ¬TimeGap.Early c k m 2) (hik : i < k) (hwin : m * (k - i) < k + 1) :
    ‖critical k c‖ ^ 2 * FoldScale.rate c i ≤ ‖dyn c (k + 1)‖ / 2 ∧
    (‖critical k c‖ / ‖critical i c‖) ^ 4 / 2 ≤ ‖dyn c (k + 1)‖ * Weight.term c k i ∧
    ‖dyn c (k + 1)‖ * Weight.term c k i ≤ ‖dyn c (k + 1)‖ * Weight.energy c k := by
  have hne' : ¬TimeGap.Early c k m (2 * 1) := by simpa using hne
  have hts : 1 * ‖critical k c‖ * FoldScale.rate c i ≤ ‖dyn c k‖ :=
    TimeGap.terminal_speed hna one_pos hne' hik hwin (by simp)
  have hts' : ‖critical k c‖ * FoldScale.rate c i ≤ ‖dyn c k‖ := by simpa using hts
  have hck : 0 < ‖critical k c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna k)
  have hdk1 : ‖dyn c (k + 1)‖ = 2 * ‖critical k c‖ * ‖dyn c k‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_two]
  have hrate : ‖critical k c‖ ^ 2 * FoldScale.rate c i ≤ ‖dyn c (k + 1)‖ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hts' hck.le
    rw [hdk1]
    nlinarith
  have hdual : (‖critical k c‖ ^ 2 * FoldScale.rate c i) * Weight.term c k i =
      (‖critical k c‖ / ‖critical i c‖) ^ 4 / 4 := by
    have h1 := foldRate_eq_div_weightTerm hna k i
    have hw : 0 < Weight.term c k i := weightTerm_pos_of_not_attracting hna k i
    rw [h1]
    field_simp
  have hw_nonneg : 0 ≤ Weight.term c k i := (weightTerm_pos_of_not_attracting hna k i).le
  have hfloor : (‖critical k c‖ / ‖critical i c‖) ^ 4 / 2 ≤ ‖dyn c (k + 1)‖ * Weight.term c k i := by
    have h1 : (‖critical k c‖ / ‖critical i c‖) ^ 4 / 4 ≤
        (‖dyn c (k + 1)‖ / 2) * Weight.term c k i := by
      rw [← hdual]
      exact mul_le_mul_of_nonneg_right hrate hw_nonneg
    linarith
  have hleE : ‖dyn c (k + 1)‖ * Weight.term c k i ≤ ‖dyn c (k + 1)‖ * Weight.energy c k := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold Weight.energy
    exact Finset.single_le_sum (fun j _ ↦ by unfold Weight.term; positivity)
      (Finset.mem_range.mpr hik)
  exact ⟨hrate, hfloor, hleE⟩

/-! ### 3. Unconditional `Shielded`-free unbounded `‖dyn c (n + 1)‖ * Weight.term` explosion -/

/-- Unconditional `Shielded`-free unbounded small-`dyn` energy explosion: for every
`c ∈ exceptional` with `¬Ample c` and arbitrary `M > 0`, `ε > 0`, `R > 0`, there exists
`δ > 0` such that eventually whenever `‖dyn c (n + 1)‖ ≤ δ` and `ε ≤ Contacts.gain c n`,
there is an earlier return `m < n` in the tight shell
`‖critical m c‖ ^ 2 ≤ (1 + R) * ‖critical n c‖ ^ 2` with
`M < ‖dyn c (n + 1)‖ * Weight.term c n m ≤ ‖dyn c (n + 1)‖ * Weight.energy c n`. -/
public theorem unbounded_dyn_mul_weightTerm_of_small_dyn_fixed_gain
    {c : ℂ} (hexc : c ∈ exceptional) (hamp : ¬Ample c)
    {M ε R : ℝ} (hM : 0 < M) (hε : 0 < ε) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ δ → ε ≤ Contacts.gain c n →
      ∃ m < n,
        dist (critical (m + 1) c) (critical (n + 1) c) ≤ R * ‖critical n c‖ ^ 2 ∧
        ‖critical m c‖ ^ 2 ≤ (1 + R) * ‖critical n c‖ ^ 2 ∧
        M < ‖dyn c (n + 1)‖ * Weight.term c n m ∧
        ‖dyn c (n + 1)‖ * Weight.term c n m ≤ ‖dyn c (n + 1)‖ * Weight.energy c n := by
  let A : ℝ := max 1 (M * (1 + R))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAM : M * (1 + R) ≤ A := le_max_right _ _
  obtain ⟨δ₀, hδ₀, hev⟩ := Local.relative hexc hamp hA1 hε hR
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, ?_⟩
  refine hev.mono fun n hn hdyn hgain ↦ ?_
  have hdyn0 : ‖dyn c (n + 1)‖ ≤ δ₀ := hdyn.trans (min_le_left _ _)
  have hdyn1 : ‖dyn c (n + 1)‖ ≤ 1 := hdyn.trans (min_le_right _ _)
  obtain ⟨i, hi_lt, hAdyn, hdist⟩ := hn hdyn0 hgain
  have hi_pos : 0 < i := by
    by_contra! hi0
    have hi_eq : i = 0 := Nat.eq_zero_of_le_zero hi0
    subst hi_eq
    have hd0 : ‖dyn c 0‖ = 1 := by simp [dyn, orbit]
    rw [hd0, mul_one] at hAdyn
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
  have hmn : m < n := by omega
  have hna : c ∉ attracting := hexc.2
  have hcm_pos : 0 < ‖critical m c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna m)
  have hcn_pos : 0 < ‖critical n c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna n)
  have hdm_pos : 0 < ‖dyn c (m + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (m + 1))
  have hsub : critical (m + 1) c - critical (n + 1) c =
      (critical m c) ^ 2 - (critical n c) ^ 2 := by
    simp only [critical]
    ring
  have hcm_sq : ‖critical m c‖ ^ 2 ≤ (1 + R) * ‖critical n c‖ ^ 2 := by
    have hnorm_diff : ‖(critical m c) ^ 2 - (critical n c) ^ 2‖ ≤ R * ‖critical n c‖ ^ 2 := by
      rw [← hsub, ← dist_eq_norm]
      exact hdist
    have htri := norm_add_le ((critical m c) ^ 2 - (critical n c) ^ 2) ((critical n c) ^ 2)
    rw [sub_add_cancel, norm_pow, norm_pow] at htri
    linarith
  have hterm_gt : M < ‖dyn c (n + 1)‖ * Weight.term c n m := by
    unfold Weight.term
    rw [div_pow]
    have h1 : M * (1 + R) * ‖dyn c (m + 1)‖ < ‖dyn c (n + 1)‖ := by
      have hmul := mul_le_mul_of_nonneg_right hAM hdm_pos.le
      exact hmul.trans_lt hAdyn
    have h2 : M * ‖critical m c‖ ^ 2 * ‖dyn c (m + 1)‖ <
        ‖dyn c (n + 1)‖ * ‖critical n c‖ ^ 2 := by
      calc M * ‖critical m c‖ ^ 2 * ‖dyn c (m + 1)‖
          ≤ M * ((1 + R) * ‖critical n c‖ ^ 2) * ‖dyn c (m + 1)‖ := by
            have := mul_le_mul_of_nonneg_left hcm_sq hM.le
            exact mul_le_mul_of_nonneg_right this hdm_pos.le
        _ = (M * (1 + R) * ‖dyn c (m + 1)‖) * ‖critical n c‖ ^ 2 := by ring
        _ < ‖dyn c (n + 1)‖ * ‖critical n c‖ ^ 2 :=
            mul_lt_mul_of_pos_right h1 (by positivity)
    have hrhs : ‖dyn c (n + 1)‖ * (‖critical n c‖ ^ 2 / ‖critical m c‖ ^ 2 / ‖dyn c (m + 1)‖) =
        (‖dyn c (n + 1)‖ * ‖critical n c‖ ^ 2) / (‖critical m c‖ ^ 2 * ‖dyn c (m + 1)‖) := by
      field_simp
    rw [hrhs, lt_div_iff₀ (by positivity)]
    linarith
  have hleE : ‖dyn c (n + 1)‖ * Weight.term c n m ≤ ‖dyn c (n + 1)‖ * Weight.energy c n := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    unfold Weight.energy
    exact Finset.single_le_sum (fun j _ ↦ by unfold Weight.term; positivity)
      (Finset.mem_range.mpr hmn)
  exact ⟨m, hmn, hdist, hcm_sq, hterm_gt, hleE⟩

/-- Small-`dyn` gain collapse under bounded `‖dyn c (n + 1)‖ * Weight.energy c n`: on
`c ∈ exceptional ∧ ¬Ample c`, for every `M > 0` and `ε > 0`, eventually every sufficiently
small-`dyn` scale with `‖dyn c (n + 1)‖ * Weight.energy c n ≤ M` has `Contacts.gain c n < ε`. -/
public theorem gain_lt_of_small_dyn_bounded_dyn_mul_weightEnergy
    {c : ℂ} (hexc : c ∈ exceptional) (hamp : ¬Ample c)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ δ → ‖dyn c (n + 1)‖ * Weight.energy c n ≤ M →
      Contacts.gain c n < ε := by
  obtain ⟨δ, hδ, hev⟩ :=
    unbounded_dyn_mul_weightTerm_of_small_dyn_fixed_gain hexc hamp hM hε one_pos
  refine ⟨δ, hδ, hev.mono fun n hn hdyn hE ↦ ?_⟩
  by_contra! hgain
  obtain ⟨_, _, _, _, hgt, hleE⟩ := hn hdyn hgain
  linarith

/-- `Shielded`-free zero-area criterion for small-`dyn` fixed-gain scales with bounded
`‖dyn c (n + 1)‖ * Weight.energy c n`. -/
public theorem ample_of_frequently_small_dyn_fixed_gain_bounded_dyn_mul_weightEnergy
    {c : ℂ} (hexc : c ∈ exceptional) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hfreq : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
      ‖dyn c (n + 1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n ∧
      ‖dyn c (n + 1)‖ * Weight.energy c n ≤ M) :
    Ample c := by
  by_contra hamp
  obtain ⟨δ, hδ, hev⟩ :=
    gain_lt_of_small_dyn_bounded_dyn_mul_weightEnergy hexc hamp hM hε
  obtain ⟨n, ⟨hdyn, hgain, hE⟩, hlt⟩ := ((hfreq δ hδ).and_eventually hev).exists
  exact (hlt hdyn hE).not_ge hgain

/-- Unconditional planar measure zero for `InfiniteReturns` parameters having arbitrarily
small-`dyn` fixed-gain scales with bounded `‖dyn c (n + 1)‖ * Weight.energy c n` (no `Shielded`
assumption). -/
public theorem infiniteReturns_small_dyn_fixed_gain_bounded_dyn_mul_weightEnergy_null :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ M > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n ∧
        ‖dyn c (n + 1)‖ * Weight.energy c n ≤ M} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, M, hM, ε, hε, hfreq⟩
  exact ⟨hinf,
    ample_of_frequently_small_dyn_fixed_gain_bounded_dyn_mul_weightEnergy
      hinf.exceptional_mem hM hε hfreq⟩

/-! ### 4. `RescaleRetreat` (`¬Wall` / `Crowd.Bounded`) → Branch (a) forcing -/

/-- `¬Wall` forces Branch (a): at any `Shielded c k B` scale with `¬Wall c k k B A₀ ε`
(`4 ≤ A₀`, `0 < ε ≤ 1`), `‖dyn c (k + 1)‖` is bounded below by `K > 0`, so any
`Local.Scaled c (k + 1) A K₁` scale with `C ^ 2 + 1 ≤ K₁ * K` automatically satisfies the full
Branch (a) `C`-ball cardinality cap, inner-ball exclusion, and outer-tail `Weight.energy`
decomposition. -/
public theorem branch_a_of_shielded_not_wall {B C A A₀ ε : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) (hA₀ : 4 ≤ A₀) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (K : ℝ) (M : ℕ) (A' : ℝ), 0 < K ∧ 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ} {K₁ : ℝ},
      InfiniteReturns c → Shielded c k B → ¬Span.Retreat.Wall c k k B A₀ ε →
      Local.Scaled c (k + 1) A K₁ → C ^ 2 + 1 ≤ K₁ * K →
      let S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
      let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
      K < ‖dyn c (k + 1)‖ ∧
      S.card ≤ M ∧
      (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A ^ 2 * A' / K ^ 2) ∧
      Weight.energy c k = (∑ i ∈ S, Weight.term c k i) + (∑ i ∈ Sout, Weight.term c k i) := by
  obtain ⟨K, hK, hsmall⟩ := Span.Retreat.small hB hA₀ hε hε1
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hK
  refine ⟨K, M, A', hK, hA', fun {c k K₁} hinf hsh hnw hsc hK₁ ↦ ?_⟩
  have hdyn_gt : K < ‖dyn c (k + 1)‖ := by
    by_contra! hle
    exact hnw (hsmall hinf.exceptional_mem.2 hsh hle)
  obtain ⟨hcard, _, hsum, hsplit⟩ := hcap hinf hsh hsc hdyn_gt.le hK₁
  exact ⟨hdyn_gt, hcard, hsum, hsplit.1⟩

/-- `Crowd.Bounded` forces Branch (a): at any `Shielded c k B` scale with
`Crowd.Bounded c k k 8 M₀`, `‖dyn c (k + 1)‖` is bounded below by `K > 0`, triggering the full
Branch (a) `C`-ball cardinality cap and outer-tail `Weight.energy` decomposition whenever
`Local.Scaled c (k + 1) A K₁` holds with `C ^ 2 + 1 ≤ K₁ * K`. -/
public theorem branch_a_of_shielded_crowd_bounded {B C A M₀ : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hA : 0 < A) :
    ∃ (K : ℝ) (M : ℕ) (A' : ℝ), 0 < K ∧ 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ} {K₁ : ℝ},
      InfiniteReturns c → Shielded c k B → Span.Crowd.Bounded c k k 8 M₀ →
      Local.Scaled c (k + 1) A K₁ → C ^ 2 + 1 ≤ K₁ * K →
      let S := (Finset.range k).filter (fun i ↦ ‖critical i c‖ ≤ C * ‖critical k c‖)
      let Sout := (Finset.range k).filter (fun i ↦ C * ‖critical k c‖ < ‖critical i c‖)
      K < ‖dyn c (k + 1)‖ ∧
      S.card ≤ M ∧
      (∑ i ∈ S, Weight.term c k i) ≤ (M : ℝ) * (4 * A ^ 2 * A' / K ^ 2) ∧
      Weight.energy c k = (∑ i ∈ S, Weight.term c k i) + (∑ i ∈ Sout, Weight.term c k i) := by
  obtain ⟨K, hK, hesc⟩ := Span.Retreat.escape hB M₀
  obtain ⟨M, A', hA', hcap⟩ := shielded_local_scaled_ball_card_and_energy_cap hB hC hA hK
  refine ⟨K, M, A', hK, hA', fun {c k K₁} hinf hsh hbd hsc hK₁ ↦ ?_⟩
  have hdyn_gt : K < ‖dyn c (k + 1)‖ := by
    by_contra! hle
    exact hesc hinf.exceptional_mem.2 hsh hle hbd
  obtain ⟨hcard, _, hsum, hsplit⟩ := hcap hinf hsh hsc hdyn_gt.le hK₁
  exact ⟨hdyn_gt, hcard, hsum, hsplit.1⟩

end MandelbrotArea.Periods
