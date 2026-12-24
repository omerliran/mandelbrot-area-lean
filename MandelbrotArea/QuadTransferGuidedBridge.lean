module

public import MandelbrotArea.QuadTransferFoldDuality
public import MandelbrotArea.RimReturnGapFence
public import MandelbrotArea.RimReturnGapSamples
public import MandelbrotArea.RimReturnGapFoldGrowth
public import MandelbrotArea.SurgeryWholeProductCritical
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Guided-Scale Fold Duality, Simultaneous Mirror-Return Resonance, and WholeProduct Bridge

This module advances the `QuadTransferFoldDuality` / `RimReturnGapFold` / `Surgery.WholeProduct`
interface along three interconnected directions:

1. **Mirror-return filtering & `(k + 1)`-element simultaneous fold-resonance obstruction**:
   Every active fold index `i ∈ I` in `FoldScale.Active c n R I` satisfies
   `Folds.Encounter c c n R (n - (i + 1))`, which by `Folds.Encounter.early` forces
   `‖critical (n - (i + 1)) c‖ < R`. Defining the pure, `Active`-free mirror-return finset
   `nearMirror c n R := (Finset.range n).filter (fun i ↦ ‖critical (n - (i + 1)) c‖ < R)`,
   we prove:
   - `active_subset_nearMirror`: `I ⊆ nearMirror c n R`.
   - Sharpened mirror-restricted finite-resonance and high-`Weight.term` coverage and zero-area
     criteria (`infiniteReturns_mirror_resonant_foldRate_null`,
     `infiniteReturns_mirror_high_weightTerm_tail_null`), restricting sums from `Finset.range n \ J`
     down to `nearMirror c n ((1 + 2 * L ^ (2 ^ k)) * ‖critical n c‖) \ J`.
   - Pure visit-count zero-area criterion (`infiniteReturns_bounded_near_returns_null`): if
     infinitely often at shielded proximity-drop returns `n` there are at most `k` earlier
     iterates `r < n` with `‖critical r c‖ < (1 + L ^ (2 ^ k)) * ‖critical n c‖`, then `Ample c`.
   - Greedy `(k + 1)`-element simultaneous resonance obstruction on `¬Ample c`
     (`simultaneous_mirror_fold_obstruction_of_not_ample`): eventually at every shielded
     proximity-drop return `n`, there exists a `(k + 1)`-element subset
     `K ⊆ nearMirror c n ((1 + 2 * L ^ (2 ^ k)) * ‖critical n c‖)` on which **every** `i ∈ K`
     simultaneously satisfies
       `1 < L ^ (2 ^ k) * (nearMirror ...).card * (‖critical n c‖ ^ 2 * FoldScale.rate c i)`
     and
       `Weight.term c n i < (L ^ (2 ^ k) * (nearMirror ...).card / 4) * (‖critical n c‖ / ‖critical i c‖) ^ 4`,
     together with the corresponding `(k + 1)`-fold product inequalities over `K`.

2. **Direct `Guided`-scale squeeze & elimination of `Shielded`**:
   At any `Guided c N k L η` scale (`0 < η < 1`), `Guided.earlier_width` + `Guided.size` give
   the elementary explicit bound `‖critical k c‖ ^ 2 * FoldScale.rate c i ≤ stretch (1 - η) ^ 2`
   for all `i < k` (without invoking `FoldScale.uniform`), yielding the exact two-sided squeeze
   on `Weight.term c k i` and eliminating `Shielded` via `Guided.shielded`. Combined with
   `proximity_drop_of_gain_succ`, `Contacts.gain c (k + 1) ≥ δ` directly triggers the mirror-return
   and visit-count coverage criteria at `Guided` scales.

3. **`Surgery.WholeProduct.critical_obstruction` / `critical_coverage` bridge to `Weight.term`
   and `Guided` scales**:
   Translating `Surgery.WholeProduct.critical_obstruction` into `QuadTransfer` observables, we
   prove that on `c ∈ exceptional ∧ ¬Ample c`, eventually at every `n` with
   `‖dyn c (n + 1)‖ ≤ B` and `δ ≤ Contacts.gain c n`, there exist `i + j < n` with:
   - strict multiplier drop `A * ‖dyn c i‖ < ‖dyn c n‖`,
   - small critical product `2 * A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < B * ‖critical n c‖`,
   - explicit `Weight.term` lower bounds
     `(A / B) * (‖critical n c‖ / ‖critical i c‖) ^ 3 < Weight.term c n i` and
     `(A / B) * (‖critical n c‖ * ‖critical j c‖ ^ 2 / ‖critical i c‖ ^ 3) < Weight.term c n i`,
   - and at `Guided` scales (`Guided c N k L η` with `δ ≤ Contacts.gain c k`), `Guided.upper`
     discharges `‖dyn c (k + 1)‖ ≤ 4 * stretch (1 - η) ^ 2` automatically, forcing
     `A * ‖critical k c‖ * ‖dyn c i‖ < 2 * stretch (1 - η) ^ 4`.
   Dually, `Surgery.WholeProduct.critical_coverage` yields pure multiplier-ratio, critical-product,
   and `Guided`-scale zero-area criteria for `InfiniteReturns`.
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
open MandelbrotArea.Univalent

/-! ### 1. Mirror-return finset, visit-count coverage, and `(k + 1)`-element resonance -/

/-- The pure, `Active`-free finset of earlier indices `i < n` whose mirror return time
`n - (i + 1)` satisfies `‖critical (n - (i + 1)) c‖ < R`. -/
@[expose] public def nearMirror (c : ℂ) (n : ℕ) (R : ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun i ↦ ‖critical (n - (i + 1)) c‖ < R)

/-- Every active fold set `I` at scale `(n, R)` is contained in `nearMirror c n R`. -/
public lemma active_subset_nearMirror {c : ℂ} {n : ℕ} {R : ℝ} {I : Finset ℕ}
    (hI : Active c n R I) : I ⊆ nearMirror c n R := by
  intro i hi
  obtain ⟨hlt, henc⟩ := hI i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, henc.early.2⟩

/-- The cardinality of `nearMirror c n R` equals the cardinality of the earlier-visit finset
`{r < n | ‖critical r c‖ < R}`. -/
public lemma card_nearMirror_eq_card_nearVisits (c : ℂ) (n : ℕ) (R : ℝ) :
    (nearMirror c n R).card =
      ((Finset.range n).filter (fun r ↦ ‖critical r c‖ < R)).card := by
  refine Finset.card_bij (fun i _ ↦ n - (i + 1)) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hr, hlt⟩
    rw [Finset.mem_range] at hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h₁ : i₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have h₂ : i₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    omega
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrr, hlt⟩
    rw [Finset.mem_range] at hrr
    refine ⟨n - (r + 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    have hsub : n - (n - (r + 1) + 1) = r := by omega
    rwa [hsub]

/-- Mirror-restricted finite-resonance coverage: it suffices to bound the tail sum of
`‖critical n c‖ ^ 2 * FoldScale.rate c i` over `nearMirror c n R \ J` rather than all of
`Finset.range n \ J`. -/
public theorem ample_of_frequently_mirror_resonant_foldRate {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ k : ℕ,
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
        ∃ J : Finset ℕ, J.card ≤ k ∧
          L ^ (2 ^ k : ℕ) *
            ∑ i ∈ nearMirror c n ((1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖) \ J,
              ‖critical n c‖ ^ 2 * FoldScale.rate c i ≤ 1) →
      Ample c := by
  obtain ⟨L, hL, hcov⟩ := FoldScale.tail_coverage hδ hB
  refine ⟨L, hL, fun {c} hna k hfreq ↦ hcov hna k ?_⟩
  refine hfreq.mono fun n ⟨m, hm, hsh, hdrop, J, hJcard, hsum⟩ ↦
    ⟨m, hm, hsh, hdrop, J, hJcard, fun I hI ↦ ?_⟩
  have hsub : I \ J ⊆ nearMirror c n ((1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖) \ J :=
    Finset.sdiff_subset_sdiff (active_subset_nearMirror hI) Finset.Subset.rfl
  have hle : ∑ i ∈ I \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c i ≤
      ∑ i ∈ nearMirror c n ((1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖) \ J,
        ‖critical n c‖ ^ 2 * FoldScale.rate c i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
      mul_nonneg (sq_nonneg _) (FoldScale.rate_nonneg c i)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hsum

/-- Zero-area criterion for `InfiniteReturns` with mirror-restricted finite-resonance tails. -/
public theorem infiniteReturns_mirror_resonant_foldRate_null {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ k : ℕ,
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
          (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
          ∃ J : Finset ℕ, J.card ≤ k ∧
            L ^ (2 ^ k : ℕ) *
              ∑ i ∈ nearMirror c n ((1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖) \ J,
                ‖critical n c‖ ^ 2 * FoldScale.rate c i ≤ 1} = 0 := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_mirror_resonant_foldRate hδ hB
  refine ⟨L, hL, fun k ↦ measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null⟩
  exact ⟨hc.1, hamp hc.1.exceptional_mem.2 k hc.2⟩

/-- Mirror-restricted high-`Weight.term` tail coverage: bounding `Weight.term c n i` from below
on `nearMirror c n R \ J` forces `Ample c`. -/
public theorem ample_of_frequently_mirror_high_weightTerm_tail {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ k : ℕ,
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
        ∃ J : Finset ℕ, J.card ≤ k ∧
          L ^ (2 ^ k : ℕ) *
            ∑ i ∈ nearMirror c n ((1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖) \ J,
              (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i) ≤ 1) →
      Ample c := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_mirror_resonant_foldRate hδ hB
  refine ⟨L, hL, fun {c} hna k hfreq ↦ hamp hna k ?_⟩
  refine hfreq.mono fun n ⟨m, hm, hsh, hdrop, J, hJcard, hsum⟩ ↦
    ⟨m, hm, hsh, hdrop, J, hJcard, ?_⟩
  have heq : ∑ i ∈ nearMirror c n ((1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖) \ J,
      ‖critical n c‖ ^ 2 * FoldScale.rate c i =
      ∑ i ∈ nearMirror c n ((1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖) \ J,
        (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i) :=
    Finset.sum_congr rfl fun i _ ↦ foldRate_eq_div_weightTerm hna n i
  rwa [heq]

/-- Zero-area criterion for `InfiniteReturns` with mirror-restricted high-`Weight.term` tails. -/
public theorem infiniteReturns_mirror_high_weightTerm_tail_null {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ k : ℕ,
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
          (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
          ∃ J : Finset ℕ, J.card ≤ k ∧
            L ^ (2 ^ k : ℕ) *
              ∑ i ∈ nearMirror c n ((1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖) \ J,
                (‖critical n c‖ / ‖critical i c‖) ^ 4 / (4 * Weight.term c n i) ≤ 1} = 0 := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_mirror_high_weightTerm_tail hδ hB
  refine ⟨L, hL, fun k ↦ measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null⟩
  exact ⟨hc.1, hamp hc.1.exceptional_mem.2 k hc.2⟩

/-- Pure visit-count coverage: if infinitely often at shielded proximity-drop returns `n` there
are at most `k` earlier iterates `r < n` with `‖critical r c‖ < (1 + L ^ (2 ^ k)) * ‖critical n c‖`,
then `Ample c`. -/
public theorem ample_of_frequently_bounded_near_returns {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ∀ k : ℕ,
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
        ((Finset.range n).filter
          (fun r ↦ ‖critical r c‖ < (1 + L ^ (2 ^ k : ℕ)) * ‖critical n c‖)).card ≤ k) →
      Ample c := by
  obtain ⟨L, hL, hcov⟩ := FoldScale.coverage hδ hB
  refine ⟨L, hL, fun {c} hna k hfreq ↦ hcov hna k ?_⟩
  refine hfreq.mono fun n ⟨m, hm, hsh, hdrop, hcard⟩ ↦
    ⟨m, hm, hsh, hdrop, Folds.sparse_of_visits fun J hJ ↦ ?_⟩
  have hsub : J ⊆ (Finset.range n).filter
      (fun r ↦ ‖critical r c‖ < (1 + L ^ (2 ^ k : ℕ)) * ‖critical n c‖) := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hJ r hr).1, (hJ r hr).2⟩
  exact (Finset.card_le_card hsub).trans hcard

/-- Zero-area criterion for `InfiniteReturns` with bounded near-return counts at shielded
proximity-drop returns. -/
public theorem infiniteReturns_bounded_near_returns_null {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ k : ℕ,
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
          (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
          ((Finset.range n).filter
            (fun r ↦ ‖critical r c‖ < (1 + L ^ (2 ^ k : ℕ)) * ‖critical n c‖)).card ≤ k} = 0 := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_bounded_near_returns hδ hB
  refine ⟨L, hL, fun k ↦ measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null⟩
  exact ⟨hc.1, hamp hc.1.exceptional_mem.2 k hc.2⟩

/-- Purely combinatorial greedy peeling lemma: if every subset obtained by deleting at most `k`
elements from `I` has sum `> S`, then `I` contains a `(k + 1)`-element subset `K ⊆ I`
whose every element exceeds `S / I.card`. -/
private lemma exists_card_succ_subset_large {I : Finset ℕ} {f : ℕ → ℝ} {S : ℝ}
    (hS : 0 ≤ S) (hf : ∀ i ∈ I, 0 ≤ f i) (k : ℕ)
    (htail : ∀ J : Finset ℕ, J.card ≤ k → S < ∑ i ∈ I \ J, f i) :
    ∃ K : Finset ℕ, K ⊆ I ∧ K.card = k + 1 ∧ ∀ i ∈ K, S < (I.card : ℝ) * f i := by
  suffices h : ∀ t ≤ k + 1, ∃ K : Finset ℕ, K ⊆ I ∧ K.card = t ∧
      ∀ i ∈ K, S < (I.card : ℝ) * f i from h (k + 1) le_rfl
  intro t ht
  induction t with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
  | succ t ih =>
    obtain ⟨K, hKI, hKcard, hKlarge⟩ := ih (Nat.le_of_succ_le ht)
    have hK_le_k : K.card ≤ k := by omega
    have hsum : S < ∑ i ∈ I \ K, f i := htail K hK_le_k
    have hne : (I \ K).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum
      linarith
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := (I \ K).exists_max_image f hne
    have hsum_le : ∑ i ∈ I \ K, f i ≤ ((I \ K).card : ℝ) * f i₀ := by
      calc ∑ i ∈ I \ K, f i
          ≤ ∑ _i ∈ I \ K, f i₀ := Finset.sum_le_sum fun i hi ↦ hi₀_max i hi
        _ = ((I \ K).card : ℝ) * f i₀ := by simp [nsmul_eq_mul]
    have hi₀_I : i₀ ∈ I := (Finset.mem_sdiff.mp hi₀_mem).1
    have hi₀_notK : i₀ ∉ K := (Finset.mem_sdiff.mp hi₀_mem).2
    have hcard_le : ((I \ K).card : ℝ) ≤ (I.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
    have hi₀_large : S < (I.card : ℝ) * f i₀ :=
      lt_of_lt_of_le (lt_of_lt_of_le hsum hsum_le)
        (mul_le_mul_of_nonneg_right hcard_le (hf i₀ hi₀_I))
    refine ⟨insert i₀ K, Finset.insert_subset hi₀_I hKI,
      by rw [Finset.card_insert_of_notMem hi₀_notK, hKcard], ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiK
    · exact hi₀_large
    · exact hKlarge i hiK

/-- Sharp `(k + 1)`-element simultaneous mirror-return fold-resonance obstruction on `¬Ample c`:
for every `k : ℕ`, eventually at every shielded proximity-drop return `n`, there is a
`(k + 1)`-element subset `K ⊆ nearMirror c n ((1 + 2 * L ^ (2 ^ k)) * ‖critical n c‖)`
whose every element simultaneously satisfies the sharp `(nearMirror ...).card` fold-rate lower
bound and dual `Weight.term` upper bound, together with the `(k + 1)`-fold product bounds. -/
private lemma prod_lt_prod_of_pos {K : Finset ℕ} {f g : ℕ → ℝ}
    (hne : K.Nonempty) (hf : ∀ i ∈ K, 0 < f i) (hfg : ∀ i ∈ K, f i < g i) :
    ∏ i ∈ K, f i < ∏ i ∈ K, g i := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hfg a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 < f a := hf a (Finset.mem_cons_self a s)
    have hfs : 0 < ∏ i ∈ s, f i :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hga : f a < g a := hfg a (Finset.mem_cons_self a s)
    have hgs : ∏ i ∈ s, f i < ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
         (fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))
    exact mul_lt_mul'' hga hgs hfa.le hfs.le

public theorem simultaneous_mirror_fold_obstruction_of_not_ample {δ B : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ k : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n →
          let R := (1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖
          let M := nearMirror c n R
          k < M.card ∧
          ∃ K : Finset ℕ, K ⊆ M ∧ K.card = k + 1 ∧
            (∀ i ∈ K,
              1 < L ^ (2 ^ k : ℕ) * (M.card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) ∧
              Weight.term c n i <
                (L ^ (2 ^ k : ℕ) * (M.card : ℝ) / 4) * (‖critical n c‖ / ‖critical i c‖) ^ 4) ∧
            1 < (L ^ (2 ^ k : ℕ) * (M.card : ℝ)) ^ (k + 1) *
              ∏ i ∈ K, (‖critical n c‖ ^ 2 * FoldScale.rate c i) ∧
            ∏ i ∈ K, Weight.term c n i <
              (L ^ (2 ^ k : ℕ) * (M.card : ℝ) / 4) ^ (k + 1) *
                ∏ i ∈ K, (‖critical n c‖ / ‖critical i c‖) ^ 4 := by
  obtain ⟨L, hL, hbur⟩ := FoldScale.burden hδ hB
  refine ⟨L, hL, fun {c} hna hnotamp k ↦ ?_⟩
  have hLpos : 0 < L := one_pos.trans_le hL
  have hLk_pos : 0 < L ^ (2 ^ k : ℕ) := pow_pos hLpos _
  filter_upwards [hbur hna hnotamp k] with n hW
  intro m hsh hm hdrop
  obtain ⟨I, hIact, hItail⟩ := hW hsh hm hdrop
  set R := (1 + 2 * L ^ (2 ^ k : ℕ)) * ‖critical n c‖
  set M := nearMirror c n R
  have hIM : I ⊆ M := active_subset_nearMirror hIact
  have htail' : ∀ J : Finset ℕ, J.card ≤ k →
      (1 / L ^ (2 ^ k : ℕ)) < ∑ i ∈ I \ J, ‖critical n c‖ ^ 2 * FoldScale.rate c i := by
    intro J hJ
    rw [div_lt_iff₀ hLk_pos, mul_comm]
    exact hItail J hJ
  obtain ⟨K, hKI, hKcard, hKlarge⟩ :=
    exists_card_succ_subset_large (S := 1 / L ^ (2 ^ k : ℕ)) (by positivity)
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (FoldScale.rate_nonneg c i)) k htail'
  have hKM : K ⊆ M := hKI.trans hIM
  have hMcard_gt : k < M.card := by
    have := Finset.card_le_card hKM
    omega
  have hIM_le : (I.card : ℝ) ≤ (M.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hIM)
  have hpoint : ∀ i ∈ K,
      1 < L ^ (2 ^ k : ℕ) * (M.card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) ∧
      Weight.term c n i <
        (L ^ (2 ^ k : ℕ) * (M.card : ℝ) / 4) * (‖critical n c‖ / ‖critical i c‖) ^ 4 := by
    intro i hi
    have hfr_pos : 0 < ‖critical n c‖ ^ 2 * FoldScale.rate c i :=
      foldRate_mul_sq_pos_of_not_attracting hna n i
    have hstep1 : 1 < L ^ (2 ^ k : ℕ) * (I.card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) := by
      have h1 := (div_lt_iff₀ hLk_pos).mp (hKlarge i hi)
      linarith [h1]
    have hfr_gt : 1 < L ^ (2 ^ k : ℕ) * (M.card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i) := by
      refine lt_of_lt_of_le hstep1 ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hIM_le hfr_pos.le) hLk_pos.le
    refine ⟨hfr_gt, ?_⟩
    have hdu := foldRate_mul_weightTerm hna n i
    have hwt_pos : 0 < Weight.term c n i := weightTerm_pos_of_not_attracting hna n i
    have hmul := mul_lt_mul_of_pos_right hfr_gt hwt_pos
    rw [one_mul, mul_assoc, hdu] at hmul
    linarith
  have hprod_fr : 1 < (L ^ (2 ^ k : ℕ) * (M.card : ℝ)) ^ (k + 1) *
      ∏ i ∈ K, (‖critical n c‖ ^ 2 * FoldScale.rate c i) := by
    have hprod1 : (∏ _i ∈ K, (1 : ℝ)) <
        ∏ i ∈ K, (L ^ (2 ^ k : ℕ) * (M.card : ℝ) * (‖critical n c‖ ^ 2 * FoldScale.rate c i)) :=
      prod_lt_prod_of_pos (Finset.card_pos.mp (by omega)) (fun _ _ ↦ zero_lt_one)
        (fun i hi ↦ (hpoint i hi).1)
    rw [Finset.prod_const_one, Finset.prod_mul_distrib, Finset.prod_const, hKcard] at hprod1
    exact hprod1
  have hprod_wt : ∏ i ∈ K, Weight.term c n i <
      (L ^ (2 ^ k : ℕ) * (M.card : ℝ) / 4) ^ (k + 1) *
        ∏ i ∈ K, (‖critical n c‖ / ‖critical i c‖) ^ 4 := by
    have hprod2 : (∏ i ∈ K, Weight.term c n i) <
        ∏ i ∈ K, ((L ^ (2 ^ k : ℕ) * (M.card : ℝ) / 4) * (‖critical n c‖ / ‖critical i c‖) ^ 4) :=
      prod_lt_prod_of_pos (Finset.card_pos.mp (by omega))
        (fun i _ ↦ weightTerm_pos_of_not_attracting hna n i)
        (fun i hi ↦ (hpoint i hi).2)
    rw [Finset.prod_mul_distrib, Finset.prod_const, hKcard] at hprod2
    exact hprod2
  exact ⟨hMcard_gt, K, hKM, hKcard, hpoint, hprod_fr, hprod_wt⟩

/-! ### 2. Direct `Guided`-scale squeeze & elimination of `Shielded` -/

/-- A positive `Contacts.gain c (n + 1)` immediately yields a proximity drop at `m = 0 ≤ n`. -/
public lemma proximity_drop_of_gain_succ {c : ℂ} (hna : c ∉ attracting) {δ : ℝ} {n : ℕ}
    (hg : δ ≤ Contacts.gain c (n + 1)) :
    (1 + δ) * proximity c (n + 1 + 0) ≤ proximity c n := by
  have hp : 0 < proximity c (n + 1) := Contacts.proximity_pos hna (n + 1)
  rw [Nat.add_zero]
  unfold Contacts.gain at hg
  rw [Nat.add_sub_cancel] at hg
  have h1 : 1 + δ ≤ proximity c n / proximity c (n + 1) := by linarith
  exact (le_div_iff₀ hp).mp h1

/-- At any `Guided c N k L η` scale, `‖critical k c‖` is within `stretch (1 - η)` of every
earlier critical iterate `‖critical i c‖` (`i ≤ k`). -/
public lemma critical_ratio_le_of_guided {c : ℂ} {N k : ℕ} {L η : ℝ}
    (hg : Guided c N k L η) {i : ℕ} (hi : i ≤ k) :
    ‖critical k c‖ ≤ stretch (1 - η) * ‖critical i c‖ := by
  have hs : 0 ≤ stretch (1 - η) := (zero_le_one.trans (stretch_one hg.small hg.one))
  exact hg.size.trans (mul_le_mul_of_nonneg_left (hg.earlier i hi) hs)

/-- Elementary `Guided`-scale upper bound on `‖critical k c‖ ^ 2 * FoldScale.rate c i`
for every `i < k`, proved directly from `Guided.earlier_width` and `Guided.size` without
`FoldScale.uniform`. -/
public lemma foldRate_mul_sq_le_of_guided {c : ℂ} (hna : c ∉ attracting) {N k : ℕ} {L η : ℝ}
    (hg : Guided c N k L η) {i : ℕ} (hi : i < k) :
    ‖critical k c‖ ^ 2 * FoldScale.rate c i ≤ stretch (1 - η) ^ 2 := by
  have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
  have hL : 0 < L := hg.pos
  have hw := hg.earlier_width (hi.trans hg.short)
  rw [Rescaling.critical_step] at hw
  have hrate : L ^ 2 * FoldScale.rate c i ≤ 1 := by
    unfold FoldScale.rate
    rw [← mul_div_assoc, div_le_one (by positivity)]
    have h2 : 2 * ‖critical i c‖ * (L ^ 2 * ‖dyn c i‖) ≤ 2 * ‖critical i c‖ * (2 * ‖critical i c‖) := by
      linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hck_sq : ‖critical k c‖ ^ 2 ≤ stretch (1 - η) ^ 2 * L ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hg.size 2
    rwa [mul_pow] at h1
  calc ‖critical k c‖ ^ 2 * FoldScale.rate c i
      ≤ (stretch (1 - η) ^ 2 * L ^ 2) * FoldScale.rate c i :=
        mul_le_mul_of_nonneg_right hck_sq (FoldScale.rate_nonneg c i)
    _ = stretch (1 - η) ^ 2 * (L ^ 2 * FoldScale.rate c i) := by ring
    _ ≤ stretch (1 - η) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hrate (sq_nonneg _)
    _ = stretch (1 - η) ^ 2 := mul_one _

/-- Elementary `Guided`-scale lower bound on `Weight.term c k i` for every `i < k`,
combining `foldRate_mul_sq_le_of_guided` with exact `FoldScale.rate` / `Weight.term` duality. -/
public lemma weightTerm_ge_of_guided {c : ℂ} (hna : c ∉ attracting) {N k : ℕ} {L η : ℝ}
    (hg : Guided c N k L η) {i : ℕ} (hi : i < k) :
    (‖critical k c‖ / ‖critical i c‖) ^ 4 / (4 * stretch (1 - η) ^ 2) ≤ Weight.term c k i := by
  have hs : 1 ≤ stretch (1 - η) := stretch_one hg.small hg.one
  have hfr_le := foldRate_mul_sq_le_of_guided hna hg hi
  have hwt_pos : 0 < Weight.term c k i := weightTerm_pos_of_not_attracting hna k i
  have hdu := foldRate_mul_weightTerm hna k i
  rw [div_le_iff₀ (by positivity)]
  have h1 : (‖critical k c‖ / ‖critical i c‖) ^ 4 / 4 ≤
      stretch (1 - η) ^ 2 * Weight.term c k i := by
    rw [← hdu]
    exact mul_le_mul_of_nonneg_right hfr_le hwt_pos.le
  linarith

/-- Elementary `Guided`-scale lower bound on `Weight.energy c k`. -/
public lemma weightEnergy_ge_of_guided {c : ℂ} (hna : c ∉ attracting) {N k : ℕ} {L η : ℝ}
    (hg : Guided c N k L η) :
    (∑ i ∈ Finset.range k, (‖critical k c‖ / ‖critical i c‖) ^ 4) / (4 * stretch (1 - η) ^ 2) ≤
      Weight.energy c k := by
  unfold Weight.energy
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i hi ↦ weightTerm_ge_of_guided hna hg (Finset.mem_range.mp hi)

/-- `Guided`-scale zero-area criterion (eliminating `Shielded`): if infinitely often a
`Guided c N k L η` scale has `δ ≤ Contacts.gain c (k + 1)` and at most `m₀` earlier iterates
`r < k` within `(1 + L₀ ^ (2 ^ m₀)) * ‖critical k c‖`, then `Ample c` → planar measure `0`. -/
public theorem infiniteReturns_guided_bounded_near_returns_null {δ η : ℝ}
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ m₀ : ℕ,
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ k : ℕ in atTop,
          (∃ N L, Guided c N k L η) ∧
          δ ≤ Contacts.gain c (k + 1) ∧
          ((Finset.range k).filter
            (fun r ↦ ‖critical r c‖ < (1 + L₀ ^ (2 ^ m₀ : ℕ)) * ‖critical k c‖)).card ≤ m₀} = 0 := by
  have hs : 1 ≤ stretch (1 - η) := stretch_one hη0 hη1
  have hB : 1 ≤ 4 * stretch (1 - η) ^ 2 := by nlinarith
  obtain ⟨L₀, hL₀, hnull⟩ := infiniteReturns_bounded_near_returns_null hδ hB
  refine ⟨L₀, hL₀, fun m₀ ↦ measure_mono_null (fun c hc ↦ ?_) (hnull m₀)⟩
  refine ⟨hc.1, hc.2.mono fun k ⟨⟨N, L, hg⟩, hgain, hcard⟩ ↦
    ⟨0, Nat.zero_le k, hg.shielded, proximity_drop_of_gain_succ hc.1.exceptional_mem.2 hgain, hcard⟩⟩

/-! ### 3. `Surgery.WholeProduct` bridge to `Weight.term`, `dyn` ratios, and `Guided` scales -/

/-- Translating `Surgery.WholeProduct.critical_obstruction` into `QuadTransfer` observables:
on `c ∈ exceptional ∧ ¬Ample c`, eventually at every `n` with `‖dyn c (n + 1)‖ ≤ B` and
`δ ≤ Contacts.gain c n`, there exist `i + j < n` forcing a strict multiplier drop
`A * ‖dyn c i‖ < ‖dyn c n‖`, a small critical product
`2 * A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < B * ‖critical n c‖`, and explicit `Weight.term`
lower bounds. -/
public theorem wholeProduct_quadTransfer_obstruction {c : ℂ}
    (hs : c ∈ exceptional) (hu : ¬Ample c)
    {δ A B : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B → δ ≤ Contacts.gain c n →
      ∃ i j : ℕ, i + j < n ∧
        A * ‖dyn c i‖ < ‖dyn c n‖ ∧
        2 * A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < B * ‖critical n c‖ ∧
        (A / B) * (‖critical n c‖ / ‖critical i c‖) ^ 3 < Weight.term c n i ∧
        (A / B) * (‖critical n c‖ * ‖critical j c‖ ^ 2 / ‖critical i c‖ ^ 3) <
          Weight.term c n i := by
  have hna : c ∉ attracting := hs.2
  filter_upwards [Surgery.WholeProduct.critical_obstruction hs hu hδ hA hB] with n hn
  intro hdyn hgain
  obtain ⟨i, j, hij, hbound⟩ := hn hdyn hgain
  have hcn : 0 < ‖critical n c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna n)
  have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
  have hcj : 0 < ‖critical j c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna j)
  have hdi : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna i)
  have hdn : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna n)
  have hstep : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := Rescaling.critical_step c n
  -- (a) l = j gives A * ‖dyn c i‖ < ‖dyn c n‖
  have hlj : A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < ‖critical j c‖ ^ 2 * ‖dyn c n‖ :=
    hbound j (by omega)
  have hratio : A * ‖dyn c i‖ < ‖dyn c n‖ := by
    have h1 : ‖critical j c‖ ^ 2 * (A * ‖dyn c i‖) < ‖critical j c‖ ^ 2 * ‖dyn c n‖ := by
      linarith
    exact lt_of_mul_lt_mul_left h1 (sq_nonneg _)
  -- (b) l = n gives 2 * A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < B * ‖critical n c‖
  have hln : A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < ‖critical n c‖ ^ 2 * ‖dyn c n‖ :=
    hbound n le_rfl
  have hprod : 2 * A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < B * ‖critical n c‖ := by
    have h2 : 2 * ‖critical n c‖ ^ 2 * ‖dyn c n‖ = ‖critical n c‖ * ‖dyn c (n + 1)‖ := by
      rw [hstep]; ring
    have h3 : ‖critical n c‖ * ‖dyn c (n + 1)‖ ≤ ‖critical n c‖ * B :=
      mul_le_mul_of_nonneg_left hdyn hcn.le
    nlinarith
  -- (c) Weight.term lower bound from (a)
  have hwt1 : (A / B) * (‖critical n c‖ / ‖critical i c‖) ^ 3 < Weight.term c n i := by
    unfold Weight.term
    rw [Rescaling.critical_step]
    have h4 : A * ‖dyn c i‖ * (2 * ‖critical n c‖) < 2 * ‖critical n c‖ * ‖dyn c n‖ := by
      nlinarith
    have h5 : 2 * A * ‖critical n c‖ * ‖dyn c i‖ < B := by linarith [h4, hstep, hdyn]
    field_simp [hB.ne', hci.ne', hdi.ne']
    have hpos : 0 < ‖critical n c‖ ^ 2 * ‖critical i c‖ ^ 3 := by positivity
    have := mul_lt_mul_of_pos_right h5 hpos
    linarith
  -- (d) Weight.term lower bound from (b)
  have hwt2 : (A / B) * (‖critical n c‖ * ‖critical j c‖ ^ 2 / ‖critical i c‖ ^ 3) <
      Weight.term c n i := by
    unfold Weight.term
    rw [Rescaling.critical_step]
    field_simp [hB.ne', hci.ne', hdi.ne']
    have hpos : 0 < ‖critical n c‖ * ‖critical i c‖ ^ 3 := by positivity
    have := mul_lt_mul_of_pos_right hprod hpos
    linarith
  exact ⟨i, j, hij, hratio, hprod, hwt1, hwt2⟩

/-- `Guided`-scale specialization of `wholeProduct_quadTransfer_obstruction`:
at a `Guided c N k L η` scale with `δ ≤ Contacts.gain c k`, `Guided.upper` discharges
`‖dyn c (k + 1)‖ ≤ 4 * stretch (1 - η) ^ 2` automatically and `Guided.earlier` + `Guided.size`
eliminate `‖critical j c‖`, forcing `A * ‖critical k c‖ * ‖dyn c i‖ < 2 * stretch (1 - η) ^ 4`. -/
public theorem guided_wholeProduct_obstruction {c : ℂ}
    (hs : c ∈ exceptional) (hu : ¬Ample c)
    {δ A η : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ {N : ℕ} {L : ℝ},
      Guided c N k L η → δ ≤ Contacts.gain c k →
        ∃ i : ℕ, i < k ∧
          A * ‖dyn c i‖ < ‖dyn c k‖ ∧
          A * ‖critical k c‖ * ‖dyn c i‖ < 2 * stretch (1 - η) ^ 4 ∧
          (A / (4 * stretch (1 - η) ^ 2)) * (‖critical k c‖ / ‖critical i c‖) ^ 3 <
            Weight.term c k i := by
  have hst : 1 ≤ stretch (1 - η) := stretch_one hη0 hη1
  have hB : 0 < 4 * stretch (1 - η) ^ 2 := by positivity
  filter_upwards [wholeProduct_quadTransfer_obstruction hs hu hδ hA hB] with k hk
  intro N L hg hgain
  obtain ⟨i, j, hij, hratio, hprod, hwt1, _⟩ := hk hg.upper hgain
  have hck : 0 < ‖critical k c‖ := norm_pos_iff.mpr (LocalSize.no_zero hs.2 k)
  have hdi : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hs.2 i)
  have hcj_ge : ‖critical k c‖ ≤ stretch (1 - η) * ‖critical j c‖ :=
    critical_ratio_le_of_guided hg (by omega)
  have hcj_sq : ‖critical k c‖ ^ 2 ≤ stretch (1 - η) ^ 2 * ‖critical j c‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hcj_ge 2
    rwa [mul_pow] at this
  have hkey : 2 * A * (‖critical k c‖ ^ 2 * ‖dyn c i‖) <
      stretch (1 - η) ^ 2 * (4 * stretch (1 - η) ^ 2 * ‖critical k c‖) := by
    have h1 : 2 * A * (‖critical k c‖ ^ 2 * ‖dyn c i‖) ≤
        stretch (1 - η) ^ 2 * (2 * A * (‖critical j c‖ ^ 2 * ‖dyn c i‖)) := by
      have := mul_le_mul_of_nonneg_right hcj_sq (by positivity : 0 ≤ 2 * A * ‖dyn c i‖)
      linarith
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hprod (by positivity))
  have hsmall : A * ‖critical k c‖ * ‖dyn c i‖ < 2 * stretch (1 - η) ^ 4 := by
    have h2 : (2 * ‖critical k c‖) * (A * ‖critical k c‖ * ‖dyn c i‖) <
        (2 * ‖critical k c‖) * (2 * stretch (1 - η) ^ 4) := by
      linarith
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  exact ⟨i, by omega, hratio, hsmall, hwt1⟩

/-- Pure multiplier-ratio zero-area criterion from `Surgery.WholeProduct.critical_coverage`:
if infinitely often `‖dyn c (n + 1)‖ ≤ B`, `δ ≤ Contacts.gain c n`, and
`∀ i < n, ‖dyn c n‖ ≤ A * ‖dyn c i‖`, then `Ample c` → planar measure `0`. -/
public theorem infiniteReturns_wholeProduct_bounded_dyn_ratio_null {δ A B : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
        ∀ i < n, ‖dyn c n‖ ≤ A * ‖dyn c i‖} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  refine ⟨hc.1, Surgery.WholeProduct.critical_coverage hc.1.exceptional_mem hδ hA hB ?_⟩
  refine hc.2.mono fun n ⟨hdyn, hgain, hratio⟩ ↦ ⟨hdyn, hgain, fun i j hij ↦ ⟨j, by omega, ?_⟩⟩
  have h1 := mul_le_mul_of_nonneg_left (hratio i (by omega)) (sq_nonneg ‖critical j c‖)
  linarith

/-- Pure critical-product zero-area criterion from `Surgery.WholeProduct.critical_coverage`:
if infinitely often `‖dyn c (n + 1)‖ ≤ B`, `δ ≤ Contacts.gain c n`, and
`∀ i j, i + j < n → ‖critical n c‖ ≤ A * (‖critical j c‖ ^ 2 * ‖dyn c i‖)`, then `Ample c` →
planar measure `0`. -/
public theorem infiniteReturns_wholeProduct_lower_bounded_product_null {δ A B : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
        ∀ i j : ℕ, i + j < n → ‖critical n c‖ ≤ A * (‖critical j c‖ ^ 2 * ‖dyn c i‖)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  refine ⟨hc.1, Surgery.WholeProduct.critical_coverage hc.1.exceptional_mem hδ
    (mul_pos (by positivity : (0 : ℝ) < B / 2) hA) hB ?_⟩
  refine hc.2.mono fun n ⟨hdyn, hgain, hlow⟩ ↦ ⟨hdyn, hgain, fun i j hij ↦ ⟨n, le_rfl, ?_⟩⟩
  have hstep : ‖dyn c (n + 1)‖ = 2 * ‖critical n c‖ * ‖dyn c n‖ := Rescaling.critical_step c n
  have hcn_le : ‖critical n c‖ ^ 2 * ‖dyn c n‖ ≤ (B / 2) * ‖critical n c‖ := by
    have h1 : 2 * (‖critical n c‖ ^ 2 * ‖dyn c n‖) = ‖critical n c‖ * ‖dyn c (n + 1)‖ := by
      rw [hstep]; ring
    have h2 : ‖critical n c‖ * ‖dyn c (n + 1)‖ ≤ ‖critical n c‖ * B :=
      mul_le_mul_of_nonneg_left hdyn (norm_nonneg _)
    linarith
  have h3 := mul_le_mul_of_nonneg_left (hlow i j hij) (by positivity : (0 : ℝ) ≤ B / 2)
  linarith

/-- `Guided`-scale multiplier-ratio zero-area criterion (eliminating `‖dyn c (k + 1)‖ ≤ B`):
if infinitely often a `Guided c N k L η` scale has `δ ≤ Contacts.gain c k` and
`∀ i < k, ‖dyn c k‖ ≤ A * ‖dyn c i‖`, then `Ample c` → planar measure `0`. -/
public theorem infiniteReturns_guided_gain_bounded_dyn_ratio_null {δ A η : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ k : ℕ in atTop,
        (∃ N L, Guided c N k L η) ∧
        δ ≤ Contacts.gain c k ∧
        ∀ i < k, ‖dyn c k‖ ≤ A * ‖dyn c i‖} = 0 := by
  have hs : 1 ≤ stretch (1 - η) := stretch_one hη0 hη1
  have hB : 0 < 4 * stretch (1 - η) ^ 2 := by positivity
  refine measure_mono_null (fun c hc ↦ ?_)
    (infiniteReturns_wholeProduct_bounded_dyn_ratio_null hδ hA hB)
  exact ⟨hc.1, hc.2.mono fun k ⟨⟨N, L, hg⟩, hgain, hratio⟩ ↦ ⟨hg.upper, hgain, hratio⟩⟩

end
end MandelbrotArea.Periods
