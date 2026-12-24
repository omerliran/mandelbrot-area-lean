module

public import MandelbrotArea.QuadTransferPartSplitBridge

/-!
# Pass 68: Deep-Return `deriv` / Partial-Sum Pinch on `interior M`/`hidden` and Half-B Rational-Pinch `Return.Pass` Bridge

This module imports only prebuilt `QuadTransferPartSplitBridge` and bridges Pass 58 (Half-B
rational two-sided pinch), Pass 59–60 (`interior M` / `hidden` derivative cap), and Pass 66
(elementary `Return.Pass` obstruction):

1. **Unconditional two-sided `deriv (critical (n + 1)) c` & `∑ (dyn c j)⁻¹` pinch on `interior M` / `hidden`:**
   - `deriv_critical_succ_pinch_of_interior`: if `ball c R ⊆ M` (`0 < R`) and
     `‖critical n c‖ < R / 16`, then `1 / 2 < ‖deriv (critical (n + 1)) c‖ ≤ 4 / R`
     (in particular `deriv (critical (n + 1)) c ≠ 0`).
   - `hidden_frequently_deriv_succ_pinched`: on `InfiniteReturns c ∧ c ∈ hidden` (`ball c R ⊆ hidden`),
     for every `δ > 0`, infinitely many `n` satisfy `‖critical n c‖ < δ` and
     `1 / 2 < ‖deriv (critical (n + 1)) c‖ ≤ 4 / R`.
   - `interior_deep_return_sum_inv_dyn_two_sided`: at every deep return `‖critical n c‖ < R / 16`
     on `InfiniteReturns c` with `ball c R ⊆ M`,
     `1 / (2 * ‖dyn c (n + 1)‖) < ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ ≤ (4 / R) / ‖dyn c (n + 1)‖`.
2. **Half-B rational-pinch `Return.Pass` zero-area locus & elementary obstruction:**
   - `halfB_frequently_descent_rational_pinch_or_gap`: on Half B (`∀ ε > 0, ∃ n, ‖dyn c n‖ < ε`),
     for every `N : ℕ`, there exist `n ≥ N` and a terminal descent pair `(n', i)` with `i < n' ≤ n`
     and `‖dyn c (n' + 1)‖ ≤ 1 / 28` obeying Pass 58's `1 / 78` gap collision OR rational two-sided
     pinch (`(4/7) * ‖dyn c n'‖ < ‖dyn c i‖ < (27/4) * ‖dyn c n'‖` and `1/28 < ‖dyn c (i + 1)‖ < 27/64`).
   - `infiniteReturns_rational_pinch_return_pass_null`: unconditional `volume = 0` for the
     rational-pinch `Return.Pass` sub-locus (`1/28 < ‖dyn c (i + 1)‖ < 27/64 ∧ Return.Pass c i` i.o.).
   - `not_ample_eventually_rational_pinch_elementary_obstruction`: on `InfiniteReturns c ∧ ¬Ample c`,
     eventually every `i` with `1/28 < ‖dyn c (i + 1)‖ < 27/64` satisfies `deriv (critical i) c = 0`,
     or `∃ k < i` with `‖dyn c i‖ * ‖critical k c‖ ≤ 2 * i * ‖critical i c‖ * ‖dyn c k‖` or
     `‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2 ≤ (27 / 8) * i * ‖deriv (critical k) c‖ ^ 2`.

Honest status: `infiniteReturns_rational_pinch_return_pass_null` is an unconditional zero-area
theorem for that sub-locus; unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity

/-- **Two-sided constant pinch `1 / 2 < ‖deriv (critical (n + 1)) c‖ ≤ 4 / R` at any deep return inside `interior M`:** -/
public theorem deriv_critical_succ_pinch_of_interior {c : ℂ} {R : ℝ} {n : ℕ}
    (hR : 0 < R) (hball : ball c R ⊆ M) (hdeep : ‖critical n c‖ < R / 16) :
    1 / 2 < ‖deriv (critical (n + 1)) c‖ ∧
    ‖deriv (critical (n + 1)) c‖ ≤ 4 / R ∧
    deriv (critical (n + 1)) c ≠ 0 := by
  have hcap_n : ‖deriv (critical n) c‖ ≤ 4 / R := CenterCount.interior_cap hball hR n
  have hcap_s : ‖deriv (critical (n + 1)) c‖ ≤ 4 / R := CenterCount.interior_cap hball hR (n + 1)
  have hprod : ‖2 * critical n c * deriv (critical n) c‖ < 1 / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have h1 : 2 * ‖critical n c‖ * ‖deriv (critical n) c‖ ≤ 2 * ‖critical n c‖ * (4 / R) :=
      mul_le_mul_of_nonneg_left hcap_n (by positivity)
    have h2 : 2 * ‖critical n c‖ * (4 / R) < 2 * (R / 16) * (4 / R) := by
      have h4R : 0 < 4 / R := by positivity
      nlinarith
    have h3 : 2 * (R / 16) * (4 / R) = 1 / 2 := by field_simp [hR.ne']; ring
    linarith
  have hrec := param_succ c n
  have htri : (1 : ℝ) ≤ ‖deriv (critical (n + 1)) c‖ + ‖2 * critical n c * deriv (critical n) c‖ := by
    have h1 : (1 : ℂ) = deriv (critical (n + 1)) c - 2 * critical n c * deriv (critical n) c := by
      rw [hrec]; ring
    have hn : ‖(1 : ℂ)‖ ≤ ‖deriv (critical (n + 1)) c‖ + ‖2 * critical n c * deriv (critical n) c‖ := by
      rw [h1]
      exact norm_sub_le _ _
    simpa using hn
  have hlow : 1 / 2 < ‖deriv (critical (n + 1)) c‖ := by linarith
  have hne : deriv (critical (n + 1)) c ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hlow
    norm_num at hlow
  exact ⟨hlow, hcap_s, hne⟩

/-- **Frequent deep returns with `1 / 2 < ‖deriv (critical (n + 1)) c‖ ≤ 4 / R` on `hidden`:** -/
public theorem hidden_frequently_deriv_succ_pinched {c : ℂ} {R δ : ℝ}
    (s : InfiniteReturns c) (hR : 0 < R) (hball : ball c R ⊆ hidden) (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop,
      ‖critical n c‖ < δ ∧
      1 / 2 < ‖deriv (critical (n + 1)) c‖ ∧
      ‖deriv (critical (n + 1)) c‖ ≤ 4 / R := by
  have hsubM : ball c R ⊆ M := hball.trans (fun _ hx ↦ interior_subset hx.1)
  have hmin : 0 < min δ (R / 16) := lt_min hδ (by positivity)
  refine (infiniteReturns_frequently_small_critical s hmin).mono fun n hn ↦ ?_
  have hlt_δ : ‖critical n c‖ < δ := lt_of_lt_of_le hn (min_le_left _ _)
  have hlt_R : ‖critical n c‖ < R / 16 := lt_of_lt_of_le hn (min_le_right _ _)
  obtain ⟨hlow, hup, _⟩ := deriv_critical_succ_pinch_of_interior hR hsubM hlt_R
  exact ⟨hlt_δ, hlow, hup⟩

/-- **Exact two-sided `Θ(1 / ‖dyn c (n + 1)‖)` asymptotic for `‖∑_{j ≤ n + 1} (dyn c j)⁻¹‖` at every deep return inside `interior M`:** -/
public theorem interior_deep_return_sum_inv_dyn_two_sided {c : ℂ} {R : ℝ} {n : ℕ}
    (s : InfiniteReturns c) (hR : 0 < R) (hball : ball c R ⊆ M) (hdeep : ‖critical n c‖ < R / 16) :
    1 / (2 * ‖dyn c (n + 1)‖) < ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ ∧
    ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ ≤ (4 / R) / ‖dyn c (n + 1)‖ := by
  obtain ⟨hlow, hup, _⟩ := deriv_critical_succ_pinch_of_interior hR hball hdeep
  have hd_ne : dyn c (n + 1) ≠ 0 := s.nonzero (n + 1)
  have hd_pos : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr hd_ne
  have hratio : ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ =
      ‖deriv (critical (n + 1)) c‖ / ‖dyn c (n + 1)‖ := by
    rw [← norm_div, ratio_up_to hd_ne]
  rw [hratio]
  constructor
  · rw [div_lt_div_iff₀ (by positivity) hd_pos]
    nlinarith
  · exact div_le_div_of_nonneg_right hup hd_pos.le

/-- **Half B unconditionally produces arbitrarily late terminal descent pairs obeying Pass 58's `1/78` gap collision or rational two-sided pinch:** -/
public theorem halfB_frequently_descent_rational_pinch_or_gap {c : ℂ}
    (s : InfiniteReturns c) (hinf : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖dyn c n‖ < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ n' i : ℕ, i < n' ∧ n' ≤ n ∧
      ‖dyn c (n' + 1)‖ ≤ 1 / 28 ∧
      ((∃ j < n' - i, ‖critical j c - critical n' c‖ * ‖dyn c n'‖ < 1 / 78) ∨
        ((4 / 7 : ℝ) * ‖dyn c n'‖ < ‖dyn c i‖ ∧
          ‖dyn c i‖ < (27 / 4 : ℝ) * ‖dyn c n'‖ ∧
          1 / 28 < ‖dyn c (i + 1)‖ ∧ ‖dyn c (i + 1)‖ < 27 / 64)) := by
  have hfreq := (infiniteReturns_halfB_strict_record_minima s (A := 1 / 28) (by norm_num) hinf)
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hn_ge, hle, _⟩ := hfreq N
  obtain ⟨n', hn'_le, i, hi_lt, hle28, _, hpinch⟩ := descent_terminal_rational_pinch s hle
  exact ⟨n, hn_ge, n', i, hi_lt, hn'_le, hle28, hpinch⟩

/-- **Unconditional zero-area theorem for the Half-B rational-pinch `Return.Pass` sub-locus (`K = 27 / 64`):** -/
public theorem infiniteReturns_rational_pinch_return_pass_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ i : ℕ in atTop,
        1 / 28 < ‖dyn c (i + 1)‖ ∧ ‖dyn c (i + 1)‖ < 27 / 64 ∧ Return.Pass c i} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  obtain ⟨s, hfreq⟩ := hc
  refine ⟨s.exceptional_mem.1, Return.from_returns (K := 27 / 64) (by norm_num) (hfreq.mono ?_)⟩
  rintro i ⟨_, hlt, hpass⟩
  exact ⟨hpass, hlt.le⟩

/-- **On `InfiniteReturns c ∧ ¬Ample c`, eventually every rational-pinch index `1/28 < ‖dyn c (i + 1)‖ < 27/64` obeys the elementary `¬Return.Pass` tri-dichotomy (with `8 * (27 / 64) = 27 / 8`):** -/
public theorem not_ample_eventually_rational_pinch_elementary_obstruction {c : ℂ}
    (s : InfiniteReturns c) (hna : ¬Ample c) :
    ∀ᶠ i : ℕ in atTop,
      1 / 28 < ‖dyn c (i + 1)‖ → ‖dyn c (i + 1)‖ < 27 / 64 →
        deriv (critical i) c = 0 ∨
        (0 < i ∧ ∃ k < i, ‖dyn c i‖ * ‖critical k c‖ ≤ 2 * (i : ℝ) * ‖critical i c‖ * ‖dyn c k‖) ∨
        (0 < i ∧ ∃ k < i, ‖dyn c (k + 1)‖ * ‖deriv (critical i) c‖ ^ 2 ≤
          (27 / 8 : ℝ) * (i : ℝ) * ‖deriv (critical k) c‖ ^ 2) := by
  have hnf : ∀ᶠ i : ℕ in atTop, ¬(Return.Pass c i ∧ ‖dyn c (i + 1)‖ ≤ 27 / 64) :=
    not_frequently.mp fun hf ↦ hna (Return.from_returns (K := 27 / 64) (by norm_num) hf)
  filter_upwards [hnf] with i hi _ hlt
  have hnp : ¬Return.Pass c i := fun hp ↦ hi ⟨hp, hlt.le⟩
  rcases not_return_pass_explicit_tri_dichotomy s hnp with h0 | hdyn | ⟨hi_pos, k, hk, hder⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hdyn)
  · right; right
    refine ⟨hi_pos, k, hk, ?_⟩
    have hmul : 8 * (i : ℝ) * ‖dyn c (i + 1)‖ * ‖deriv (critical k) c‖ ^ 2 ≤
        8 * (i : ℝ) * (27 / 64) * ‖deriv (critical k) c‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlt.le (by positivity)) (sq_nonneg _)
    linarith

end
end MandelbrotArea.Periods
