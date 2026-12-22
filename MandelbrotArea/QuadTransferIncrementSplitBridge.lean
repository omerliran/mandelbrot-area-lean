module

public import MandelbrotArea.QuadTransferErrorSumCoverageBridge

/-!
# Pass 66: Exact Algebraic Unpacking of `Return.increment`, Elementary `Return.Pass` Criterion, and Half-A Forward Obstruction

This module imports only prebuilt `QuadTransferErrorSumCoverageBridge` and algebraically unpacks
`Return.increment c (Return.radius c i) (Return.width c i) k`:

1. **Exact two-term upper bound on `Return.increment`:**
   - `return_increment_le_two_terms`: on any `InfiniteReturns c` with `deriv (critical i) c ≠ 0`,
     `Return.increment c (Return.radius c i) (Return.width c i) k ≤
       (‖critical i c‖ * ‖dyn c k‖) / (‖dyn c i‖ * ‖critical k c‖) +
       4 * (‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2) / (‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2)`.
2. **Elementary `¬Return.Pass` tri-dichotomy & sufficient `Return.Pass` criterion:**
   - `return_increment_spike_dichotomy`: `1 ≤ i * increment` splits into a pure dynamical ratio
     spike `‖dyn c i‖ * ‖critical k c‖ ≤ 2 * i * ‖critical i c‖ * ‖dyn c k‖` or a pure
     parameter-derivative drop `‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2 ≤ 8 * i * ‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2`.
   - `not_return_pass_explicit_tri_dichotomy`: every `¬Return.Pass c i` on `InfiniteReturns c`
     satisfies `deriv (critical i) c = 0` or one of the two elementary inequalities for some `k < i`.
   - `return_pass_of_elementary_bounds`: contrapositive sufficient criterion for `Return.Pass c i`
     with all `Return.*` definitions eliminated.
3. **Unconditional zero-area locus & Half-A `¬Ample c` forward obstruction:**
   - `infiniteReturns_elementary_return_pass_locus_null`: unconditional `volume = 0` for the
     sub-locus where the two elementary bounds hold at infinitely many `i` with `‖dyn c (i + 1)‖ ≤ K`.
   - `halfA_frequently_paired_explicit_forward_obstruction_of_not_ample`: on Half A
     (`∀ m, η ≤ ‖dyn c m‖`) with `¬Ample c`, infinitely many arbitrarily deep `Paired` returns
     satisfy `deriv (critical i) c = 0`, or `∃ k < i` with
     `η * ‖critical k c‖ ≤ 4 * i * ‖critical i c‖ ^ 2 * ‖dyn c k‖` or
     `η * ‖deriv (critical i) c‖ ^ 2 ≤ 8 * i * K * ‖deriv (critical k) c‖ ^ 2`.

Honest status: `infiniteReturns_elementary_return_pass_locus_null` is an unconditional zero-area
theorem for that sub-locus; unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity

/-- **Exact two-term upper bound on `Return.increment c (Return.radius c i) (Return.width c i) k`:** -/
public theorem return_increment_le_two_terms {c : ℂ} {i k : ℕ}
    (s : InfiniteReturns c) (hder : deriv (critical i) c ≠ 0) :
    Return.increment c (Return.radius c i) (Return.width c i) k ≤
      (‖critical i c‖ * ‖dyn c k‖) / (‖dyn c i‖ * ‖critical k c‖) +
      4 * (‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2) /
        (‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2) := by
  have hPi_pos : 0 < ‖critical i c‖ := norm_pos_iff.mpr (s.no_center i)
  have hPk_pos : 0 < ‖critical k c‖ := norm_pos_iff.mpr (s.no_center k)
  have hDi_pos : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (s.nonzero i)
  have hDk_pos : 0 < ‖dyn c k‖ := norm_pos_iff.mpr (s.nonzero k)
  have hDk1_pos : 0 < ‖dyn c (k + 1)‖ := norm_pos_iff.mpr (s.nonzero (k + 1))
  have hDeri_pos : 0 < ‖deriv (critical i) c‖ := norm_pos_iff.mpr hder
  have hDi1_eq : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
  have hDk1_eq : ‖dyn c (k + 1)‖ = 2 * ‖critical k c‖ * ‖dyn c k‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
  unfold Return.increment Return.scale Return.linear Return.radius Return.width
  have hden_pos : 0 < ‖critical i c‖ / ‖dyn c i‖ * ‖dyn c (k + 1)‖ := by positivity
  have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
    nlinarith [sq_nonneg (a - b)]
  have h1 : (‖critical i c‖ / ‖dyn c i‖ * ‖dyn c k‖ +
      ‖deriv (critical k) c‖ * (2 * ‖critical i c‖ / ‖deriv (critical i) c‖)) ^ 2 /
      (‖critical i c‖ / ‖dyn c i‖ * ‖dyn c (k + 1)‖) ≤
      (2 * (‖critical i c‖ / ‖dyn c i‖ * ‖dyn c k‖) ^ 2 +
        2 * (‖deriv (critical k) c‖ * (2 * ‖critical i c‖ / ‖deriv (critical i) c‖)) ^ 2) /
      (‖critical i c‖ / ‖dyn c i‖ * ‖dyn c (k + 1)‖) :=
    div_le_div_of_nonneg_right (hsq _ _) hden_pos.le
  have h2 : (2 * (‖critical i c‖ / ‖dyn c i‖ * ‖dyn c k‖) ^ 2 +
        2 * (‖deriv (critical k) c‖ * (2 * ‖critical i c‖ / ‖deriv (critical i) c‖)) ^ 2) /
      (‖critical i c‖ / ‖dyn c i‖ * ‖dyn c (k + 1)‖) =
      (‖critical i c‖ * ‖dyn c k‖) / (‖dyn c i‖ * ‖critical k c‖) +
      4 * (‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2) /
        (‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2) := by
    rw [add_div]
    congr 1
    · rw [hDk1_eq]
      field_simp [hPi_pos.ne', hPk_pos.ne', hDi_pos.ne', hDk_pos.ne']
    · rw [hDi1_eq]
      field_simp [hPi_pos.ne', hDi_pos.ne', hDk1_pos.ne', hDeri_pos.ne']
      ring
  exact h1.trans_eq h2

/-- **Elementary two-branch dichotomy from a single-step `Return.increment` spike:** -/
public theorem return_increment_spike_dichotomy {c : ℂ} {i k : ℕ}
    (s : InfiniteReturns c) (hder : deriv (critical i) c ≠ 0) (hi : 0 < i)
    (hspike : 1 ≤ (i : ℝ) * Return.increment c (Return.radius c i) (Return.width c i) k) :
    ‖dyn c i‖ * ‖critical k c‖ ≤ 2 * (i : ℝ) * ‖critical i c‖ * ‖dyn c k‖ ∨
    ‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2 ≤
      8 * (i : ℝ) * ‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2 := by
  have hPi_pos : 0 < ‖critical i c‖ := norm_pos_iff.mpr (s.no_center i)
  have hPk_pos : 0 < ‖critical k c‖ := norm_pos_iff.mpr (s.no_center k)
  have hDi_pos : 0 < ‖dyn c i‖ := norm_pos_iff.mpr (s.nonzero i)
  have hDk1_pos : 0 < ‖dyn c (k + 1)‖ := norm_pos_iff.mpr (s.nonzero (k + 1))
  have hDeri_pos : 0 < ‖deriv (critical i) c‖ := norm_pos_iff.mpr hder
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have htwo := return_increment_le_two_terms (k := k) s hder
  have hmul : 1 ≤ (i : ℝ) * ((‖critical i c‖ * ‖dyn c k‖) / (‖dyn c i‖ * ‖critical k c‖) +
      4 * (‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2) /
        (‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2)) :=
    hspike.trans (mul_le_mul_of_nonneg_left htwo hi_pos.le)
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have ht1 : (i : ℝ) * ((‖critical i c‖ * ‖dyn c k‖) / (‖dyn c i‖ * ‖critical k c‖)) < 1 / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  have ht2 : (i : ℝ) * (4 * (‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2) /
      (‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2)) < 1 / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- **Elementary tri-dichotomy for any failed `Return.Pass c i` on `InfiniteReturns c`:** -/
public theorem not_return_pass_explicit_tri_dichotomy {c : ℂ} {i : ℕ}
    (s : InfiniteReturns c) (hnp : ¬Return.Pass c i) :
    deriv (critical i) c = 0 ∨
    (0 < i ∧ ∃ k < i, ‖dyn c i‖ * ‖critical k c‖ ≤ 2 * (i : ℝ) * ‖critical i c‖ * ‖dyn c k‖) ∨
    (0 < i ∧ ∃ k < i, ‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2 ≤
      8 * (i : ℝ) * ‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2) := by
  by_cases hder : deriv (critical i) c = 0
  · exact Or.inl hder
  · rcases not_return_pass_zero_deriv_or_increment_spike s hnp with h0 | ⟨hi, k, hk, hsp⟩
    · exact Or.inl h0
    · rcases return_increment_spike_dichotomy s hder hi hsp with hd | hp
      · exact Or.inr (Or.inl ⟨hi, k, hk, hd⟩)
      · exact Or.inr (Or.inr ⟨hi, k, hk, hp⟩)

/-- **Elementary sufficient criterion for `Return.Pass c i` (all `Return.*` internals eliminated):** -/
public theorem return_pass_of_elementary_bounds {c : ℂ} {i : ℕ}
    (s : InfiniteReturns c) (hder : deriv (critical i) c ≠ 0)
    (hdyn : ∀ k < i, 2 * (i : ℝ) * ‖critical i c‖ * ‖dyn c k‖ < ‖dyn c i‖ * ‖critical k c‖)
    (hderiv : ∀ k < i, 8 * (i : ℝ) * ‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2 <
      ‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2) :
    Return.Pass c i := by
  by_contra hnp
  rcases not_return_pass_explicit_tri_dichotomy s hnp with h0 | ⟨_, k, hk, hd⟩ | ⟨_, k, hk, hp⟩
  · exact hder h0
  · exact (hdyn k hk).not_ge hd
  · exact (hderiv k hk).not_ge hp

/-- **Unconditional zero-area theorem for the elementary `Return.Pass` sub-locus:** -/
public theorem infiniteReturns_elementary_return_pass_locus_null {K : ℝ} (hK : 0 < K) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ i : ℕ in atTop,
        ‖dyn c (i + 1)‖ ≤ K ∧
        deriv (critical i) c ≠ 0 ∧
        (∀ k < i, 2 * (i : ℝ) * ‖critical i c‖ * ‖dyn c k‖ < ‖dyn c i‖ * ‖critical k c‖) ∧
        (∀ k < i, 8 * (i : ℝ) * ‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2 <
          ‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  obtain ⟨s, hfreq⟩ := hc
  refine ⟨s.exceptional_mem.1, Return.from_returns hK (hfreq.mono ?_)⟩
  rintro i ⟨hup, hder, hdyn, hderiv⟩
  exact ⟨return_pass_of_elementary_bounds s hder hdyn hderiv, hup⟩

/-- **Explicit Half A + `¬Ample c` forward obstruction at infinitely many deep `Paired` returns:** -/
public theorem halfA_frequently_paired_explicit_forward_obstruction_of_not_ample :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, ∀ η : ℝ, InfiniteReturns c → ¬Ample c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
        ∀ δ : ℝ, 0 < δ →
          ∃ᶠ i : ℕ in atTop,
            ‖critical i c‖ < δ ∧
            η ≤ ‖dyn c (i + 1)‖ ∧
            ‖dyn c (i + 1)‖ ≤ K ∧
            (deriv (critical i) c = 0 ∨
              (0 < i ∧ ∃ k < i,
                η * ‖critical k c‖ ≤ 4 * (i : ℝ) * ‖critical i c‖ ^ 2 * ‖dyn c k‖) ∨
              (0 < i ∧ ∃ k < i,
                η * ‖deriv (critical i) c‖ ^ 2 ≤
                  8 * (i : ℝ) * K * ‖deriv (critical k) c‖ ^ 2)) := by
  obtain ⟨ε, K, hε, hK, hfreq⟩ := halfA_frequently_paired_not_stable_of_not_ample
  refine ⟨ε, K, hε, hK, fun c η s hna hη hlower δ hδ ↦ (hfreq c η s hna hη hlower δ hδ).mono ?_⟩
  rintro i ⟨hcrit, hlow, hup, _, _, hnp, _⟩
  refine ⟨hcrit, hlow, hup, ?_⟩
  rcases not_return_pass_explicit_tri_dichotomy s hnp with h0 | ⟨hi, k, hk, hd⟩ | ⟨hi, k, hk, hp⟩
  · exact Or.inl h0
  · right; left
    refine ⟨hi, k, hk, ?_⟩
    have hDi1_eq : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
      rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
    have h1 : η * ‖critical k c‖ ≤ 2 * ‖critical i c‖ * (‖dyn c i‖ * ‖critical k c‖) := by
      have := mul_le_mul_of_nonneg_right hlow (norm_nonneg (critical k c))
      rw [hDi1_eq] at this
      linarith
    have h2 := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 * ‖critical i c‖)
    linarith
  · right; right
    refine ⟨hi, k, hk, ?_⟩
    have h1 : η * ‖deriv (critical i) c‖ ^ 2 ≤ ‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hlower (k + 1)) (sq_nonneg _)
    have h2 : 8 * (i : ℝ) * ‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2 ≤
        8 * (i : ℝ) * K * ‖deriv (critical k) c‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup (by positivity)) (sq_nonneg _)
    linarith

end
end MandelbrotArea.Periods
