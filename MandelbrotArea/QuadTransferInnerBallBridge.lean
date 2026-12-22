module

public import MandelbrotArea.QuadTransferLocalScaleBridge
public import MandelbrotArea.FoldCoverage
public import MandelbrotArea.FoldDichotomy
public import MandelbrotArea.RescaleShieldTransport

/-!
# QuadTransfer–InnerBall, FoldCoverage/Dichotomy, and ShieldTransport Bridge

This module pairs the `Local.Scaled` / `Low` upper bounds on `Weight.term` from
`QuadTransferLocalScaleBridge` with the `Shielded` quartic lower bound `weightTerm_ge_of_shielded`
from `QuadTransferFoldDuality`, and bridges the resulting return-free inner-ball squeeze into
`FoldCoverage`, `FoldDichotomy`, `ProjectionRate.collapse`, and `RescaleShieldTransport`:

1. **Inner-ball return-free squeeze & uniform `Weight.term` cap**:
   At any `Shielded c k B` + `Local.Scaled c (k + 1) A K` scale, every earlier iterate `i < k`
   in the comparison disk `dist (critical (i + 1) c) (critical (k + 1) c) ≤ K * ‖critical k c‖^2 * ‖dyn c (k + 1)‖`
   satisfies
   - `‖dyn c (k + 1)‖ * ‖critical k c‖ ^ 2 ≤ 4 * A * A' * ‖critical i c‖ ^ 2`
     (i.e. `Real.sqrt (‖dyn c (k + 1)‖ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖`), and
   - `‖dyn c (k + 1)‖ ^ 2 * Weight.term c k i ≤ 4 * A ^ 2 * A'`.
   Whenever `2 ≤ K * ‖dyn c (k + 1)‖` and `‖dyn c (k + 1)‖ ≤ 4 * A * A'`, this inner-ball lower
   bound holds **globally for all `i < k`**. Combined with `RescaleShieldSamples.Span.shielded_samples`,
   every `InfiniteReturns c` has unconditionally infinitely many `Shielded` scales with either
   `‖dyn c (k + 1)‖ < δ₀` or a uniform global return-free inner ball
   `∀ i < k, Real.sqrt (δ₀ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖`.

2. **Large-derivative record-return, precritical collapse, and zero-area criterion**:
   At any `Shielded c k B` + `Local.Scaled c (k + 1) A K` scale (`1 ≤ A, K, B, T`) with
   `4 * A * A' * T ^ 2 < ‖dyn c (k + 1)‖`, every earlier iterate `i < k` satisfies
   `T * ‖critical k c‖ < ‖critical i c‖`, forcing `Folds.Test c k T 0` and full-depth precritical
   collapse via `ProjectionRate.collapse`. Via `ample_of_frequently_bounded_near_returns`,
   frequent occurrence at `Shielded` proximity-drop scales implies `Ample c` (planar measure `0`
   on `InfiniteReturns`), and contrapositively forces an unconditional upper bound
   `‖dyn c (n + 1)‖ ≤ M` on `¬Ample c`.

3. **`Low` → `Local.Scaled` and `FoldCoverage` / `FoldDichotomy` ↔ `Weight.energy` bridges**:
   `Low c A (k + 1)` implies `Local.Scaled c (k + 1) A K` for every `K`, yielding distance-free
   `Weight.term` bounds and global inner-ball bounds at `Low` + `Shielded` scales. Bridging
   `FoldCoverage.records` and `FoldCoverage.coverage` into `Weight.energy` proves that on
   `¬Ample c`, `Low c A (period H) ∧ Gap c H δ ∧ Shielded c (period H - 1) B` forces
   `((m + 1 : ℕ) : ℝ) / (4 * A' * C ^ 4) ≤ Weight.energy c (period H - 1)` eventually for every
   `m`, with the dual zero-area criterion for small `Weight.energy`. Bridging
   `FoldDichotomy.alternatives` with `equal_coverage` forces `Folds.Grouped (Folds.Region c H δ L m)`
   eventually on `¬Ample c` along bounded-derivative `Gap` components.

4. **`RescaleShieldTransport.split_close` + `ProjectionRate.collapse` transport collapse**:
   Combining `Span.split_close`, `Span.first_root`, and `ProjectionRate.collapse`, any two
   hyperbolic centers `a₁, a₂` in `closedBall c (R / (1 + δ))` splitting at depths `i₁ + 1 + j₁`
   and `i₂ + 1 + j₂` (`j₁, j₂ < m`) under a `T`-return-free window yield transported precritical
   roots `z₁, z₂` in `closedBall c (C * ‖critical n c‖ ^ 2)` collapsing to
   `dist z₁ z₂ < ε * ‖critical n c‖ ^ 2`.
-/

@[expose] public section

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

/-! ### 1. Inner-ball return-free squeeze and uniform `Weight.term` cap -/

/-- Pairing `weightTerm_le_of_local_scaled` with `weightTerm_ge_of_shielded` yields an explicit
inner-ball return-free bound and a uniform `Weight.term` cap for every earlier iterate `i < k`
in the `Local.Scaled` comparison disk. -/
public theorem inner_ball_and_weightTerm_cap_of_shielded_local_scaled {B : ℝ} (hB : 1 ≤ B) :
    ∃ A' : ℝ, 1 ≤ A' ∧ ∀ {c : ℂ} {k i : ℕ} {A K : ℝ},
      c ∉ attracting → 0 < A → Shielded c k B → Local.Scaled c (k + 1) A K → i < k →
      dist (critical (i + 1) c) (critical (k + 1) c) ≤
        K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ →
      ‖dyn c (k + 1)‖ * ‖critical k c‖ ^ 2 ≤ 4 * A * A' * ‖critical i c‖ ^ 2 ∧
      Real.sqrt (‖dyn c (k + 1)‖ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖ ∧
      ‖dyn c (k + 1)‖ ^ 2 * Weight.term c k i ≤ 4 * A ^ 2 * A' := by
  obtain ⟨A', hA', hge⟩ := weightTerm_ge_of_shielded hB
  refine ⟨A', hA', fun {c k i A K} hna hA hsh hS hi hd ↦ ?_⟩
  have hck : 0 < ‖critical k c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna k)
  have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
  have hdk : 0 < ‖dyn c (k + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (k + 1))
  have hlo : (‖critical k c‖ / ‖critical i c‖) ^ 4 / (4 * A') ≤ Weight.term c k i :=
    hge hna hsh i hi
  have hhi : Weight.term c k i ≤ (A / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2 :=
    weightTerm_le_of_local_scaled hna hS hi hd
  have hcmp : (‖critical k c‖ / ‖critical i c‖) ^ 4 / (4 * A') ≤
      (A / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2 := hlo.trans hhi
  have hqpos : 0 < (‖critical k c‖ / ‖critical i c‖) ^ 2 := by positivity
  have h4A' : 0 < 4 * A' := by positivity
  have hratio_sq : (‖critical k c‖ / ‖critical i c‖) ^ 2 ≤ 4 * A * A' / ‖dyn c (k + 1)‖ := by
    have hmul : (‖critical k c‖ / ‖critical i c‖) ^ 4 ≤
        (4 * A * A' / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2 := by
      have h1 := (div_le_iff₀ h4A').mp hcmp
      calc (‖critical k c‖ / ‖critical i c‖) ^ 4
          ≤ (A / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2 * (4 * A') := h1
        _ = (4 * A * A' / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2 := by ring
    have hpow : (‖critical k c‖ / ‖critical i c‖) ^ 4 =
        (‖critical k c‖ / ‖critical i c‖) ^ 2 * (‖critical k c‖ / ‖critical i c‖) ^ 2 := by ring
    rw [hpow] at hmul
    exact le_of_mul_le_mul_right hmul hqpos
  have hsq : ‖dyn c (k + 1)‖ * ‖critical k c‖ ^ 2 ≤ 4 * A * A' * ‖critical i c‖ ^ 2 := by
    have h1 : ‖critical k c‖ ^ 2 / ‖critical i c‖ ^ 2 ≤ 4 * A * A' / ‖dyn c (k + 1)‖ := by
      rwa [div_pow] at hratio_sq
    have h2 := (div_le_div_iff₀ (by positivity : 0 < ‖critical i c‖ ^ 2) hdk).mp h1
    linarith
  have hsqrt : Real.sqrt (‖dyn c (k + 1)‖ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖ := by
    have h4AA' : 0 < 4 * A * A' := by positivity
    have hsq_le : (Real.sqrt (‖dyn c (k + 1)‖ / (4 * A * A')) * ‖critical k c‖) ^ 2 ≤
        ‖critical i c‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ h4AA']
      linarith
    exact le_of_sq_le_sq hsq_le hci.le
  have hcap : ‖dyn c (k + 1)‖ ^ 2 * Weight.term c k i ≤ 4 * A ^ 2 * A' := by
    have h1 : Weight.term c k i ≤ (A / ‖dyn c (k + 1)‖) * (4 * A * A' / ‖dyn c (k + 1)‖) :=
      hhi.trans (mul_le_mul_of_nonneg_left hratio_sq (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖dyn c (k + 1)‖)
    have heq : ‖dyn c (k + 1)‖ ^ 2 * ((A / ‖dyn c (k + 1)‖) * (4 * A * A' / ‖dyn c (k + 1)‖)) =
        4 * A ^ 2 * A' := by field_simp [hdk.ne']
    linarith
  exact ⟨hsq, hsqrt, hcap⟩

/-- Global return-free inner ball: whenever `2 ≤ K * ‖dyn c (k + 1)‖` and
`‖dyn c (k + 1)‖ ≤ 4 * A * A'`, the inner-ball lower bound holds for **all** earlier iterates
`i < k` without any distance hypothesis. -/
public theorem global_inner_ball_of_shielded_local_scaled {B : ℝ} (hB : 1 ≤ B) :
    ∃ A' : ℝ, 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ} {A K : ℝ},
      c ∉ attracting → 0 < A → Shielded c k B → Local.Scaled c (k + 1) A K →
      2 ≤ K * ‖dyn c (k + 1)‖ → ‖dyn c (k + 1)‖ ≤ 4 * A * A' →
      ∀ i < k,
        ‖dyn c (k + 1)‖ * ‖critical k c‖ ^ 2 ≤ 4 * A * A' * ‖critical i c‖ ^ 2 ∧
        Real.sqrt (‖dyn c (k + 1)‖ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖ := by
  obtain ⟨A', hA', hloc⟩ := inner_ball_and_weightTerm_cap_of_shielded_local_scaled hB
  refine ⟨A', hA', fun {c k A K} hna hA hsh hS hK hdle i hi ↦ ?_⟩
  have hci : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
  have hdk : 0 < ‖dyn c (k + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (k + 1))
  have h4AA' : 0 < 4 * A * A' := by positivity
  by_cases hle : ‖critical i c‖ ≤ ‖critical k c‖
  · have hd : dist (critical (i + 1) c) (critical (k + 1) c) ≤
        K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by
      have hdist : dist (critical (i + 1) c) (critical (k + 1) c) ≤
          ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := by
        calc dist (critical (i + 1) c) (critical (k + 1) c)
            ≤ dist (critical (i + 1) c) c + dist c (critical (k + 1) c) := dist_triangle _ _ _
          _ = dist (critical (i + 1) c) c + dist (critical (k + 1) c) c := by rw [dist_comm c]
          _ = ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := by rw [square_distance, square_distance]
      have hsq_le : ‖critical i c‖ ^ 2 ≤ ‖critical k c‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have h2k : 2 * ‖critical k c‖ ^ 2 ≤ K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by
        have := mul_le_mul_of_nonneg_right hK (sq_nonneg ‖critical k c‖)
        linarith
      linarith
    have hres := hloc hna hA hsh hS hi hd
    exact ⟨hres.1, hres.2.1⟩
  · push Not at hle
    have hsq_lt : ‖critical k c‖ ^ 2 ≤ ‖critical i c‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle.le 2
    have hsq : ‖dyn c (k + 1)‖ * ‖critical k c‖ ^ 2 ≤ 4 * A * A' * ‖critical i c‖ ^ 2 :=
      mul_le_mul hdle hsq_lt (sq_nonneg _) h4AA'.le
    have hsqrt : Real.sqrt (‖dyn c (k + 1)‖ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖ := by
      have hsq_le : (Real.sqrt (‖dyn c (k + 1)‖ / (4 * A * A')) * ‖critical k c‖) ^ 2 ≤
          ‖critical i c‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ h4AA']
        linarith
      exact le_of_sq_le_sq hsq_le hci.le
    exact ⟨hsq, hsqrt⟩

/-- Unconditional `Span.shielded_samples` inner-ball dichotomy for every `InfiniteReturns c`:
at arbitrarily small scales `k`, either `‖dyn c (k + 1)‖ < δ₀` or **all** earlier iterates
`i < k` stay outside the uniform inner ball `Real.sqrt (δ₀ / (4 * A * A')) * ‖critical k c‖`. -/
public theorem unconditional_shielded_samples_inner_ball_or_small_dyn :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ δ₀ ε : ℝ, 0 < δ₀ → 0 < ε →
      ∃ B A' : ℝ, 1 ≤ B ∧ 1 ≤ A' ∧
        ∀ c : ℂ, InfiniteReturns c →
          ∃ᶠ k : ℕ in atTop,
            ‖critical k c‖ < ε ∧ ‖dyn c (k + 1)‖ ≤ A ∧ Shielded c k B ∧
            (‖dyn c (k + 1)‖ < δ₀ ∨
              ∀ i < k, Real.sqrt (δ₀ / (4 * A * A')) * ‖critical k c‖ ≤ ‖critical i c‖) := by
  obtain ⟨A, hA2, hsamples⟩ := Span.shielded_samples
  refine ⟨A, hA2, fun δ₀ ε hδ₀ hε ↦ ?_⟩
  let K : ℝ := 2 / δ₀
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨B, hB1, hB⟩ := hsamples K hK0
  obtain ⟨A', hA'1, hglob⟩ := global_inner_ball_of_shielded_local_scaled hB1
  refine ⟨B, A', hB1, hA'1, fun c hinf ↦ ?_⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  have hApos : 0 < A := by linarith
  have h4AA' : 0 < 4 * A * A' := by positivity
  refine (hB c hinf ε hε).mono fun k hk ↦ ?_
  rcases hk with ⟨hck, hdk_le, hSc, hsh⟩
  refine ⟨hck, hdk_le, hsh, ?_⟩
  by_cases hsmall : ‖dyn c (k + 1)‖ < δ₀
  · exact Or.inl hsmall
  · right
    push Not at hsmall
    have hKmul : 2 ≤ K * ‖dyn c (k + 1)‖ := by
      have h1 : 2 / δ₀ * δ₀ ≤ 2 / δ₀ * ‖dyn c (k + 1)‖ :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      have heq : 2 / δ₀ * δ₀ = 2 := by field_simp [hδ₀.ne']
      simpa [K, heq] using h1
    have hdle : ‖dyn c (k + 1)‖ ≤ 4 * A * A' := by nlinarith
    intro i hi
    have hgi := (hglob hna hApos hsh hSc hKmul hdle i hi).2
    have hmono : Real.sqrt (δ₀ / (4 * A * A')) ≤ Real.sqrt (‖dyn c (k + 1)‖ / (4 * A * A')) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsmall h4AA'.le)
    exact (mul_le_mul_of_nonneg_right hmono (norm_nonneg _)).trans hgi

/-! ### 2. Large-derivative record-return, precritical collapse, and zero-area criterion -/

/-- At any `Shielded c k B` + `Local.Scaled c (k + 1) A K` scale (`1 ≤ A, K, B, T`) with
`4 * A * A' * T ^ 2 < ‖dyn c (k + 1)‖`, `k` is a strict `T`-factor record return and satisfies
`Folds.Test c k T 0`. -/
public theorem record_return_and_test_of_shielded_local_scaled_large_dyn {B : ℝ} (hB : 1 ≤ B) :
    ∃ A' : ℝ, 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ} {A K T : ℝ},
      c ∉ attracting → 1 ≤ A → 1 ≤ K → 1 ≤ T →
      Shielded c k B → Local.Scaled c (k + 1) A K →
      4 * A * A' * T ^ 2 < ‖dyn c (k + 1)‖ →
      (∀ i < k, T * ‖critical k c‖ < ‖critical i c‖) ∧
      ((Finset.range k).filter (fun r ↦ ‖critical r c‖ < T * ‖critical k c‖)).card = 0 ∧
      Folds.Test c k T 0 := by
  obtain ⟨A', hA', hloc⟩ := inner_ball_and_weightTerm_cap_of_shielded_local_scaled hB
  refine ⟨A', hA', fun {c k A K T} hna hA hK hT hsh hS hdyn ↦ ?_⟩
  have hck : 0 < ‖critical k c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna k)
  have hrec : ∀ i < k, T * ‖critical k c‖ < ‖critical i c‖ := by
    intro i hi
    by_contra! hle
    have hT2 : T ^ 2 + 1 ≤ K * ‖dyn c (k + 1)‖ := by
      have hTsq : 1 ≤ T ^ 2 := one_le_pow₀ hT
      have hAA' : 1 ≤ A * A' := one_le_mul_of_one_le_of_one_le hA hA'
      have h4 : 2 * T ^ 2 < 4 * A * A' * T ^ 2 := by nlinarith
      have h1 : T ^ 2 + 1 < ‖dyn c (k + 1)‖ := by linarith
      have h2 : ‖dyn c (k + 1)‖ ≤ K * ‖dyn c (k + 1)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hK
      linarith
    have hd : dist (critical (i + 1) c) (critical (k + 1) c) ≤
        K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by
      have hdist : dist (critical (i + 1) c) (critical (k + 1) c) ≤
          ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := by
        calc dist (critical (i + 1) c) (critical (k + 1) c)
            ≤ dist (critical (i + 1) c) c + dist c (critical (k + 1) c) := dist_triangle _ _ _
          _ = dist (critical (i + 1) c) c + dist (critical (k + 1) c) c := by rw [dist_comm c]
          _ = ‖critical i c‖ ^ 2 + ‖critical k c‖ ^ 2 := by rw [square_distance, square_distance]
      have hsq_le : ‖critical i c‖ ^ 2 ≤ T ^ 2 * ‖critical k c‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rwa [mul_pow] at this
      have hmul : (T ^ 2 + 1) * ‖critical k c‖ ^ 2 ≤
          K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by
        have := mul_le_mul_of_nonneg_right hT2 (sq_nonneg ‖critical k c‖)
        linarith
      linarith
    have hsq := (hloc hna (by linarith) hsh hS hi hd).1
    have hsq_i : ‖critical i c‖ ^ 2 ≤ T ^ 2 * ‖critical k c‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [mul_pow] at this
    have hcontra : ‖dyn c (k + 1)‖ * ‖critical k c‖ ^ 2 ≤
        4 * A * A' * T ^ 2 * ‖critical k c‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq_i (show 0 ≤ 4 * A * A' by positivity)
      linarith
    have hstrict : 4 * A * A' * T ^ 2 * ‖critical k c‖ ^ 2 <
        ‖dyn c (k + 1)‖ * ‖critical k c‖ ^ 2 :=
      mul_lt_mul_of_pos_right hdyn (sq_pos_of_pos hck)
    linarith
  have hcard : ((Finset.range k).filter (fun r ↦ ‖critical r c‖ < T * ‖critical k c‖)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr
    exact not_lt.mpr (hrec r (Finset.mem_range.mp hr)).le
  have htest : Folds.Test c k T 0 := by
    unfold Folds.Test
    refine Folds.sparse_of_visits fun J hJ ↦ ?_
    have hJempty : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      (hrec i (hJ i hi).1).not_gt (hJ i hi).2
    simp [hJempty]
  exact ⟨hrec, hcard, htest⟩

/-- Full-depth precritical collapse at `Shielded c k B` + `Local.Scaled c (k + 1) A K` scales
with sufficiently large `‖dyn c (k + 1)‖`. -/
public theorem precritical_collapse_of_shielded_local_scaled_large_dyn
    {B A K C ε : ℝ} (hB : 1 ≤ B) (hA : 1 ≤ A) (hK : 1 ≤ K) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ} {k : ℕ},
      c ∉ attracting → Shielded c k B → Local.Scaled c (k + 1) A K →
      M < ‖dyn c (k + 1)‖ →
      ∀ {i j : ℕ} {x y : ℂ}, i < k → j < k →
        (quad c)^[i] x = 0 → (quad c)^[j] y = 0 →
        dist x c ≤ C * ‖critical k c‖ ^ 2 → dist y c ≤ C * ‖critical k c‖ ^ 2 →
        dist x y < ε * ‖critical k c‖ ^ 2 := by
  obtain ⟨T, hT, hcol⟩ := ProjectionRate.collapse hB hC hε
  obtain ⟨A', hA', hrec⟩ := record_return_and_test_of_shielded_local_scaled_large_dyn hB
  refine ⟨4 * A * A' * T ^ 2, by positivity, fun {c k} hna hsh hS hdyn {i j x y} hi hj hx hy hxc hyc ↦ ?_⟩
  have hgap := (hrec hna hA hK hT hsh hS hdyn).1
  exact hcol hna hsh le_rfl (fun r hr _ ↦ hgap r hr) hi hj hx hy hxc hyc

/-- Zero-area criterion: frequent large `‖dyn c (n + 1)‖` at `Shielded` + `Local.Scaled` +
proximity-drop scales implies `Ample c`. -/
public theorem ample_of_frequently_shielded_local_scaled_large_dyn
    {δ B A K : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hA : 1 ≤ A) (hK : 1 ≤ K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
        Local.Scaled c (n + 1) A K ∧ M < ‖dyn c (n + 1)‖) →
      Ample c := by
  obtain ⟨L, hL, hamp⟩ := ample_of_frequently_bounded_near_returns hδ hB
  obtain ⟨A', hA', hrec⟩ := record_return_and_test_of_shielded_local_scaled_large_dyn hB
  let T : ℝ := 1 + L ^ (2 ^ (0 : ℕ) : ℕ)
  have hT : 1 ≤ T := by
    have hL0 : 0 ≤ L ^ (2 ^ (0 : ℕ) : ℕ) := by positivity
    dsimp [T]; linarith
  refine ⟨4 * A * A' * T ^ 2, by positivity, fun {c} hna hfreq ↦ ?_⟩
  refine hamp hna 0 (hfreq.mono fun n hn ↦ ?_)
  rcases hn with ⟨m, hm, hsh, hdrop, hS, hdyn⟩
  have hcard0 := (hrec hna hA hK hT hsh hS hdyn).2.1
  exact ⟨m, hm, hsh, hdrop, by simpa [T] using hcard0.le⟩

/-- Planar measure `0` for `InfiniteReturns` parameters with frequent large `‖dyn c (n + 1)‖`
at `Shielded` + `Local.Scaled` + proximity-drop scales. -/
public theorem infiniteReturns_shielded_local_scaled_large_dyn_null
    {δ B A K : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hA : 1 ≤ A) (hK : 1 ≤ K) :
    ∃ M : ℝ, 0 < M ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ∃ m ≤ n, Shielded c n B ∧
          (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n ∧
          Local.Scaled c (n + 1) A K ∧ M < ‖dyn c (n + 1)‖} = 0 := by
  obtain ⟨M, hM, hamp⟩ := ample_of_frequently_shielded_local_scaled_large_dyn hδ hB hA hK
  refine ⟨M, hM, measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null⟩
  exact ⟨hc.1, hamp hc.1.exceptional_mem.2 hc.2⟩

/-- Contrapositive obstruction on `¬Ample c`: at all sufficiently large `Shielded` +
`Local.Scaled` + proximity-drop scales, `‖dyn c (n + 1)‖ ≤ M` is forced unconditionally. -/
public theorem dyn_upper_of_not_ample_of_shielded_local_scaled
    {δ B A K : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hA : 1 ≤ A) (hK : 1 ≤ K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, m ≤ n → Shielded c n B →
        (1 + δ) * proximity c (n + 1 + m) ≤ proximity c n →
        Local.Scaled c (n + 1) A K → ‖dyn c (n + 1)‖ ≤ M := by
  obtain ⟨M, hM, hamp⟩ := ample_of_frequently_shielded_local_scaled_large_dyn hδ hB hA hK
  refine ⟨M, hM, fun {c} hna hnot ↦ ?_⟩
  by_contra h
  rw [Filter.not_eventually] at h
  refine hnot (hamp hna (h.mono fun n hn ↦ ?_))
  push Not at hn
  obtain ⟨m, hm, hsh, hdrop, hS, hgt⟩ := hn
  exact ⟨m, hm, hsh, hdrop, hS, hgt⟩

/-! ### 3. `Low` → `Local.Scaled` and `FoldCoverage` / `FoldDichotomy` ↔ `Weight.energy` bridges -/

/-- `Low c A n` implies `Local.Scaled c n A K` for every `K : ℝ`. -/
public lemma localScaled_of_low {c : ℂ} {n : ℕ} {A : ℝ} (hL : Low c A n) (K : ℝ) :
    Local.Scaled c n A K :=
  fun i hi _ ↦ hL i hi

/-- Distance-free `Weight.term` upper bound, global inner-ball bound, and uniform `Weight.term`
cap at any `Low c A (k + 1)` + `Shielded c k B` scale. -/
public theorem weightTerm_and_inner_ball_of_low_shielded {B : ℝ} (hB : 1 ≤ B) :
    ∃ A' : ℝ, 1 ≤ A' ∧ ∀ {c : ℂ} {k : ℕ} {A : ℝ},
      c ∉ attracting → 0 < A → Low c A (k + 1) → Shielded c k B →
      ∀ i < k,
        Weight.term c k i ≤ (A / ‖dyn c (k + 1)‖) * (‖critical k c‖ / ‖critical i c‖) ^ 2 ∧
        ‖dyn c (k + 1)‖ * ‖critical k c‖ ^ 2 ≤ 4 * A * A' * ‖critical i c‖ ^ 2 ∧
        ‖dyn c (k + 1)‖ ^ 2 * Weight.term c k i ≤ 4 * A ^ 2 * A' := by
  obtain ⟨A', hA', hloc⟩ := inner_ball_and_weightTerm_cap_of_shielded_local_scaled hB
  refine ⟨A', hA', fun {c k A} hna hA hL hsh i hi ↦ ?_⟩
  have hck : 0 < ‖critical k c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna k)
  have hdk : 0 < ‖dyn c (k + 1)‖ := norm_pos_iff.mpr (dyn_ne_zero_of_not_attracting hna (k + 1))
  let K : ℝ := dist (critical (i + 1) c) (critical (k + 1) c) / (‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖)
  have hS : Local.Scaled c (k + 1) A K := localScaled_of_low hL K
  have hd : dist (critical (i + 1) c) (critical (k + 1) c) ≤
      K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by
    have hpos : 0 < ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ := by positivity
    have heq : K * ‖critical k c‖ ^ 2 * ‖dyn c (k + 1)‖ =
        dist (critical (i + 1) c) (critical (k + 1) c) := by
      dsimp [K]
      field_simp [hck.ne', hdk.ne']
    linarith
  have hwt := weightTerm_le_of_local_scaled hna hS hi hd
  have hres := hloc hna hA hsh hS hi hd
  exact ⟨hwt, hres.1, hres.2.2⟩

/-- Bridging `FoldCoverage.records` into `Weight.energy`: on `InfiniteReturns c ∧ ¬Ample c`,
every `Low c A (period H) ∧ Gap c H δ ∧ Shielded c (period H - 1) B` hyperbolic component forces
`Weight.energy c (period H - 1) ≥ (m + 1) / (4 * A' * C ^ 4)` (for arbitrarily large `m`)
alongside the global inner-ball bound. -/
public theorem foldCoverage_records_weightEnergy_lower_of_not_ample {B : ℝ} (hB : 1 ≤ B) :
    ∃ A A' : ℝ, 1 ≤ A ∧ 1 ≤ A' ∧ ∀ c : ℂ, InfiniteReturns c → ¬Ample c →
      (∃ᶠ n in atTop, Low c A n) ∧
      ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ C : ℝ, 1 < C ∧
        ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, period H = n → Gap c H δ →
          Shielded c (n - 1) B →
          ((m + 1 : ℕ) : ℝ) / (4 * A' * C ^ 4) ≤ Weight.energy c (n - 1) ∧
          ∀ i < n - 1,
            ‖dyn c n‖ * ‖critical (n - 1) c‖ ^ 2 ≤ 4 * A * A' * ‖critical i c‖ ^ 2 := by
  obtain ⟨A, hA, hrec⟩ := Folds.records
  obtain ⟨A', hA', hge⟩ := weightTerm_ge_of_shielded hB
  obtain ⟨A₂, hA₂, hlow⟩ := weightTerm_and_inner_ball_of_low_shielded hB
  let A₀ : ℝ := max A' A₂
  have hA₀ : 1 ≤ A₀ := hA'.trans (le_max_left _ _)
  refine ⟨A, A₀, hA, hA₀, fun c hinf hnot ↦ ?_⟩
  obtain ⟨hfreq, hor⟩ := hrec c hinf
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  refine ⟨hfreq, fun δ hδ m ↦ ?_⟩
  have hbranch := hor.resolve_left hnot δ hδ m
  obtain ⟨C, hC, hev⟩ := hbranch
  refine ⟨C, hC, hev.mono fun n hn hL H hper hgap hsh ↦ ?_⟩
  obtain ⟨J, hJcard, hJenc⟩ := hn hL H hper hgap
  have hnpos : 0 < n := hper ▸ period_pos H
  have hsub_add : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
  have hJsub : J ⊆ Finset.range (n - 1) := fun i hi ↦
    Finset.mem_range.mpr (hJenc i hi).early.1
  have hCpos : 0 < C := by linarith
  have hterm_ge : ∀ i ∈ J, 1 / (4 * A₀ * C ^ 4) ≤ Weight.term c (n - 1) i := by
    intro i hi
    have hearly := (hJenc i hi).early
    have hci_pos : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
    have hck_pos : 0 < ‖critical (n - 1) c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna (n - 1))
    have hinv : 1 / C ≤ ‖critical (n - 1) c‖ / ‖critical i c‖ := by
      rw [div_le_div_iff₀ hCpos hci_pos, one_mul]
      linarith [hearly.2]
    have hpow : (1 / C) ^ 4 ≤ (‖critical (n - 1) c‖ / ‖critical i c‖) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hinv 4
    have hwt := hge hna hsh i hearly.1
    have hdiv_le : (1 / C) ^ 4 / (4 * A₀) ≤ (‖critical (n - 1) c‖ / ‖critical i c‖) ^ 4 / (4 * A') := by
      calc (1 / C) ^ 4 / (4 * A₀)
          ≤ (1 / C) ^ 4 / (4 * A') :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
        _ ≤ (‖critical (n - 1) c‖ / ‖critical i c‖) ^ 4 / (4 * A') :=
            div_le_div_of_nonneg_right hpow (by positivity)
    have heq : (1 / C) ^ 4 / (4 * A₀) = 1 / (4 * A₀ * C ^ 4) := by field_simp [hCpos.ne', hA₀]
    linarith
  have henergy : ((m + 1 : ℕ) : ℝ) / (4 * A₀ * C ^ 4) ≤ Weight.energy c (n - 1) := by
    have hcard_le : ((m + 1 : ℕ) : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJcard
    calc ((m + 1 : ℕ) : ℝ) / (4 * A₀ * C ^ 4)
        = ((m + 1 : ℕ) : ℝ) * (1 / (4 * A₀ * C ^ 4)) := by ring
      _ ≤ (J.card : ℝ) * (1 / (4 * A₀ * C ^ 4)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ∑ _i ∈ J, (1 / (4 * A₀ * C ^ 4)) := by simp
      _ ≤ ∑ i ∈ J, Weight.term c (n - 1) i := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ i ∈ Finset.range (n - 1), Weight.term c (n - 1) i :=
          Finset.sum_le_sum_of_subset_of_nonneg hJsub fun i _ _ ↦
            (weightTerm_pos_of_not_attracting hna (n - 1) i).le
      _ = Weight.energy c (n - 1) := rfl
  refine ⟨henergy, fun i hi ↦ ?_⟩
  have hL' : Low c A (n - 1 + 1) := by rwa [hsub_add]
  have hinner := (hlow hna (by linarith) hL' hsh i hi).2.1
  rw [hsub_add] at hinner
  have hmax : 4 * A * A₂ * ‖critical i c‖ ^ 2 ≤ 4 * A * A₀ * ‖critical i c‖ ^ 2 := by
    have hle : A₂ ≤ A₀ := le_max_right A' A₂
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by positivity)) (sq_nonneg _)
  exact hinner.trans hmax

/-- Dual zero-area criterion from `FoldCoverage.coverage` and `weightTerm_ge_of_shielded`:
frequent small `Weight.energy c (period H - 1)` along `Gap c H δ ∧ Shielded c (period H - 1) B ∧
‖dyn c (period H)‖ ≤ A` implies `Ample c`. -/
public theorem ample_of_frequently_shielded_gap_small_weightEnergy
    {δ B : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (m : ℕ) :
    ∃ C A' : ℝ, 1 < C ∧ 1 ≤ A' ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → 0 < A →
      (∃ᶠ n : ℕ in atTop, ∃ H : ↑components, n ≤ period H ∧
        Gap c H δ ∧ Shielded c (period H - 1) B ∧ ‖dyn c (period H)‖ ≤ A ∧
        Weight.energy c (period H - 1) < ((m + 1 : ℕ) : ℝ) / (4 * A' * C ^ 4)) →
      Ample c := by
  obtain ⟨C, hC, hcov⟩ := Folds.coverage hδ m
  obtain ⟨A', hA', hge⟩ := weightTerm_ge_of_shielded hB
  have hCpos : 0 < C := by linarith
  refine ⟨C, A', hC, hA', fun {c A} hna hA hfreq ↦ ?_⟩
  refine hcov hna hA (hfreq.mono fun n hn ↦ ?_)
  rcases hn with ⟨H, hle, hgap, hsh, hdyn, hE⟩
  refine ⟨H, hle, hgap, ?_, hdyn⟩
  unfold Folds.Test
  refine Folds.sparse_of_visits fun J hJ ↦ ?_
  by_contra! hgt
  have hJsub : J ⊆ Finset.range (period H - 1) := fun i hi ↦ Finset.mem_range.mpr (hJ i hi).1
  have hterm_ge : ∀ i ∈ J, 1 / (4 * A' * C ^ 4) ≤ Weight.term c (period H - 1) i := by
    intro i hi
    have hci_pos : 0 < ‖critical i c‖ := norm_pos_iff.mpr (LocalSize.no_zero hna i)
    have hinv : 1 / C ≤ ‖critical (period H - 1) c‖ / ‖critical i c‖ := by
      rw [div_le_div_iff₀ hCpos hci_pos, one_mul]
      linarith [(hJ i hi).2]
    have hpow : (1 / C) ^ 4 ≤ (‖critical (period H - 1) c‖ / ‖critical i c‖) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hinv 4
    have hwt := hge hna hsh i (hJ i hi).1
    have hdiv : (1 / C) ^ 4 / (4 * A') ≤
        (‖critical (period H - 1) c‖ / ‖critical i c‖) ^ 4 / (4 * A') :=
      div_le_div_of_nonneg_right hpow (by positivity)
    have heq : (1 / C) ^ 4 / (4 * A') = 1 / (4 * A' * C ^ 4) := by field_simp [hCpos.ne', hA']
    linarith
  have hcard_le : ((m + 1 : ℕ) : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hgt
  have hE_ge : ((m + 1 : ℕ) : ℝ) / (4 * A' * C ^ 4) ≤ Weight.energy c (period H - 1) := by
    calc ((m + 1 : ℕ) : ℝ) / (4 * A' * C ^ 4)
        = ((m + 1 : ℕ) : ℝ) * (1 / (4 * A' * C ^ 4)) := by ring
      _ ≤ (J.card : ℝ) * (1 / (4 * A' * C ^ 4)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ∑ _i ∈ J, (1 / (4 * A' * C ^ 4)) := by simp
      _ ≤ ∑ i ∈ J, Weight.term c (period H - 1) i := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ i ∈ Finset.range (period H - 1), Weight.term c (period H - 1) i :=
          Finset.sum_le_sum_of_subset_of_nonneg hJsub fun i _ _ ↦
            (weightTerm_pos_of_not_attracting hna (period H - 1) i).le
      _ = Weight.energy c (period H - 1) := rfl
  linarith

/-- Planar measure `0` for `InfiniteReturns` parameters with frequent small `Weight.energy`
along `Gap` + `Shielded` + bounded-derivative hyperbolic components. -/
public theorem infiniteReturns_shielded_gap_small_weightEnergy_null
    {δ B : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (m : ℕ) :
    ∃ C A' : ℝ, 1 < C ∧ 1 ≤ A' ∧
      volume {c : ℂ | InfiniteReturns c ∧ ∃ A : ℝ, 0 < A ∧
        ∃ᶠ n : ℕ in atTop, ∃ H : ↑components, n ≤ period H ∧
          Gap c H δ ∧ Shielded c (period H - 1) B ∧ ‖dyn c (period H)‖ ≤ A ∧
          Weight.energy c (period H - 1) < ((m + 1 : ℕ) : ℝ) / (4 * A' * C ^ 4)} = 0 := by
  obtain ⟨C, A', hC, hA', hamp⟩ := ample_of_frequently_shielded_gap_small_weightEnergy hδ hB m
  refine ⟨C, A', hC, hA', measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null⟩
  rcases hc with ⟨hinf, A, hA, hfreq⟩
  exact ⟨hinf, hamp hinf.exceptional_mem.2 hA hfreq⟩

/-- Bridging `FoldDichotomy.alternatives` with `equal_coverage`: on `¬Ample c`, every
sufficiently large hyperbolic component `H` with `Gap c H δ` and `‖dyn c (period H)‖ ≤ A`
must satisfy `Folds.Grouped (Folds.Region c H δ L m) (ε * dist c (central H).val) q`. -/
public theorem foldDichotomy_grouped_of_not_ample
    {δ ε L A : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 ≤ L) (hA : 0 < A) (m q : ℕ)
    {c : ℂ} (hna : c ∉ attracting) (hnot : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, period H = n → Gap c H δ →
      ‖dyn c n‖ ≤ A →
      Folds.Grouped (Folds.Region c H δ L m) (ε * dist c (central H).val) q := by
  obtain ⟨N, halt⟩ := Folds.alternatives hδ hε hL m q
  by_contra h
  rw [Filter.not_eventually] at h
  refine hnot (equal_coverage hna N (half_pos hδ) hA (h.mono fun n hn ↦ ?_))
  push Not at hn
  obtain ⟨H, hper, hgap, hdyn, hng⟩ := hn
  refine ⟨H, hper.ge, (halt hna hgap).resolve_right hng, ?_⟩
  rwa [hper]

/-- Dual zero-area criterion from `FoldDichotomy.alternatives` + `equal_coverage`. -/
public theorem infiniteReturns_not_grouped_region_null
    {δ ε L : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 ≤ L) (m q : ℕ) :
    volume {c : ℂ | InfiniteReturns c ∧ ∃ A : ℝ, 0 < A ∧
      ∃ᶠ n : ℕ in atTop, ∃ H : ↑components, n ≤ period H ∧
        Gap c H δ ∧ ‖dyn c (period H)‖ ≤ A ∧
        ¬Folds.Grouped (Folds.Region c H δ L m) (ε * dist c (central H).val) q} = 0 := by
  obtain ⟨N, halt⟩ := Folds.alternatives hδ hε hL m q
  refine measure_mono_null (fun c hc ↦ ?_) infiniteReturns_ample_null
  rcases hc with ⟨hinf, A, hA, hfreq⟩
  have hna : c ∉ attracting := hinf.exceptional_mem.2
  refine ⟨hinf, equal_coverage hna N (half_pos hδ) hA (hfreq.mono fun n hn ↦ ?_)⟩
  rcases hn with ⟨H, hle, hgap, hdyn, hng⟩
  exact ⟨H, hle, (halt hna hgap).resolve_right hng, hdyn⟩

/-! ### 4. `RescaleShieldTransport.split_close` + `ProjectionRate.collapse` transport collapse -/

/-- Combining `Span.split_close`, `Span.first_root`, and `ProjectionRate.collapse`: under a
`Shielded c n B` return with a `T`-return-free window of length `m ≤ n`, any two hyperbolic
centers `a₁, a₂` in `closedBall c (R / (1 + δ))` splitting at depths `i₁ + 1 + j₁` and
`i₂ + 1 + j₂` (`j₁, j₂ < m`) with `‖critical iᵣ c‖ ≤ D * ‖critical n c‖` produce transported
precritical roots `z₁, z₂` in `closedBall c (C * ‖critical n c‖ ^ 2)` collapsing to
`dist z₁ z₂ < ε * ‖critical n c‖ ^ 2`. -/
public theorem transported_precritical_collapse_of_shielded_split
    {δ B D ε : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hD : 1 ≤ D) (hε : 0 < ε) :
    ∃ C T : ℝ, 1 ≤ C ∧ 1 ≤ T ∧
      ∀ {c a₁ a₂ : ℂ} {R : ℝ} {n m i₁ j₁ i₂ j₂ : ℕ},
        c ∉ attracting → 0 < R → clear c R (n + 1) →
        Shielded c n B → m ≤ n →
        (∀ r < n, n - r ≤ m → T * ‖critical n c‖ < ‖critical r c‖) →
        i₁ ≤ n → j₁ < m → i₂ ≤ n → j₂ < m →
        ‖critical i₁ c‖ ≤ D * ‖critical n c‖ → ‖critical i₂ c‖ ≤ D * ‖critical n c‖ →
        (1 + δ) * dist a₁ c ≤ R → (1 + δ) * dist a₂ c ≤ R →
        critical (i₁ + 1 + j₁) a₁ = 0 → critical (i₂ + 1 + j₂) a₂ = 0 →
        ∃ z₁ z₂ : ℂ,
          (quad c)^[j₁] z₁ = 0 ∧ (quad c)^[j₂] z₂ = 0 ∧
          dist z₁ c ≤ C * ‖critical n c‖ ^ 2 ∧ dist z₂ c ≤ C * ‖critical n c‖ ^ 2 ∧
          dist z₁ z₂ < ε * ‖critical n c‖ ^ 2 := by
  have hBD : 1 ≤ D ^ 2 * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) hB
  obtain ⟨C₁, hC₁, hsplit⟩ := Span.split_close hδ hBD
  let C : ℝ := C₁ * Span.scaleCost
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hC₁ Span.scale_one
  obtain ⟨T, hT, hcol⟩ := ProjectionRate.collapse hB hC hε
  refine ⟨C, T, hC, hT, fun {c a₁ a₂ R n m i₁ j₁ i₂ j₂} hna hR hcl hsh hm hgap
      hi₁ hj₁ hi₂ hj₂ hD₁ hD₂ ha₁ ha₂ hcr₁ hcr₂ ↦ ?_⟩
  have hsh_i : ∀ {i : ℕ}, ‖critical i c‖ ≤ D * ‖critical n c‖ →
      ∀ z ∈ zeros c n, ‖critical i c‖ ^ 2 ≤ (D ^ 2 * B) * dist z c := by
    intro i hDi z hz
    rcases hz with ⟨l, hl, hzl⟩
    have h1 : ‖critical i c‖ ^ 2 ≤ D ^ 2 * ‖critical n c‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hDi 2
      rwa [mul_pow] at this
    have h2 : ‖critical n c‖ ^ 2 ≤ B * dist z c := hsh l hl z hzl
    have h3 : D ^ 2 * ‖critical n c‖ ^ 2 ≤ D ^ 2 * (B * dist z c) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg D)
    linarith
  obtain ⟨z₁, hz₁, hdist₁⟩ := hsplit hna hR hcl hi₁ (hj₁.le.trans hm) (hsh_i hD₁) ha₁ hcr₁
  obtain ⟨z₂, hz₂, hdist₂⟩ := hsplit hna hR hcl hi₂ (hj₂.le.trans hm) (hsh_i hD₂) ha₂ hcr₂
  obtain ⟨y, hy, hy_dist⟩ := Span.first_root hna n
  have hz₁c : dist z₁ c ≤ C * ‖critical n c‖ ^ 2 := by
    have := (hdist₁ y hy).trans (mul_le_mul_of_nonneg_left hy_dist (by linarith))
    simpa [C, mul_assoc] using this
  have hz₂c : dist z₂ c ≤ C * ‖critical n c‖ ^ 2 := by
    have := (hdist₂ y hy).trans (mul_le_mul_of_nonneg_left hy_dist (by linarith))
    simpa [C, mul_assoc] using this
  exact ⟨z₁, z₂, hz₁, hz₂, hz₁c, hz₂c, hcol hna hsh hm hgap hj₁ hj₂ hz₁ hz₂ hz₁c hz₂c⟩

end MandelbrotArea.Periods
