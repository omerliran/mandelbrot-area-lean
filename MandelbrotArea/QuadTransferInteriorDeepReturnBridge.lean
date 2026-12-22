module

public import MandelbrotArea.QuadTransferHalfBReturnPinchBridge
public import MandelbrotArea.QuadTransferSlowRateProfileBridge

/-!
# Pass 69: Exact `deriv (critical (n + 1)) c → 1` Convergence, `R`-Independent Deep-Return Partial-Sum Pinch, All-`n` Polynomial Partial-Sum Cap on `interior M`, and Interior Deep-Return `Return.Pass` Elimination

This module combines Pass 68 (`QuadTransferHalfBReturnPinchBridge`) and Pass 61
(`QuadTransferSlowRateProfileBridge`) using only prebuilt `.olean` imports:

1. **Exact quantitative `deriv (critical (n + 1)) c → 1` on `interior M` (all `n`):**
   - `deriv_critical_succ_sub_one_le_of_interior`: for `ball c R ⊆ M` (`0 < R`) and EVERY `n : ℕ`,
     `‖deriv (critical (n + 1)) c - 1‖ ≤ (8 / R) * ‖critical n c‖`.
   - `hidden_frequently_deriv_succ_close_to_one`: for every `InfiniteReturns c` with `c ∈ hidden`,
     every `ε > 0`, and every `δ > 0`, infinitely many `n` satisfy both `‖critical n c‖ < δ` and
     `‖deriv (critical (n + 1)) c - 1‖ < ε`.
2. **`R`-independent universal `(1/2, 3/2)` deep-return derivative and partial-sum pinch:**
   - `interior_deep_return_deriv_and_sum_universal_pinch`: strengthening Pass 68's `4 / R` upper
     bound to the universal constant `3 / 2`: whenever `ball c R ⊆ M` and `‖critical n c‖ < R / 16`,
     `1 / 2 < ‖deriv (critical (n + 1)) c‖ < 3 / 2` and
     `1 / (2 * ‖dyn c (n + 1)‖) < ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ < 3 / (2 * ‖dyn c (n + 1)‖)`.
3. **All-`n` polynomial partial-sum cap on `interior M` (removing `SlowRate`'s `exp(ε · n^(2/3))`):**
   - `interior_all_n_sum_inv_dyn_le_optimal`: for every `InfiniteReturns c` with `ball c R ⊆ M`
     and EVERY `n : ℕ`, `‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤ (4 / R) * ((n : ℝ) + 1) ^ Optimal.exponent ≤ (4 / R) * ((n : ℝ) + 1) ^ 3`.
4. **Interior deep-return `¬Return.Pass c (n + 1)` dichotomy & unconditional zero-area sub-locus:**
   - `interior_deep_return_not_return_pass_dichotomy`: on `ball c R ⊆ M` at any deep return
     `‖critical n c‖ < R / 16`, `deriv (critical (n + 1)) c = 0` is impossible, and `¬Return.Pass c (n + 1)`
     forces either a linear critical-ratio collision or `‖dyn c (k + 1)‖ < (512 / R ^ 2) * (n + 1) * ‖dyn c (n + 2)‖`.
   - `infiniteReturns_interior_deep_return_elementary_pass_null`: unconditional `volume = 0` for
     the interior deep-return sub-locus avoiding those two elementary collisions with bounded
     post-return derivative `‖dyn c (n + 2)‖ ≤ K`.

Honest status: `infiniteReturns_interior_deep_return_elementary_pass_null` is an unconditional
zero-area theorem for that sub-locus; unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity

/-- **Exact quantitative convergence `‖deriv (critical (n + 1)) c - 1‖ ≤ (8 / R) * ‖critical n c‖` for every `n` on `interior M`:** -/
public theorem deriv_critical_succ_sub_one_le_of_interior {c : ℂ} {R : ℝ} (n : ℕ)
    (hR : 0 < R) (hball : ball c R ⊆ M) :
    ‖deriv (critical (n + 1)) c - 1‖ ≤ (8 / R) * ‖critical n c‖ := by
  have hcap : ‖deriv (critical n) c‖ ≤ 4 / R := CenterCount.interior_cap hball hR n
  have hsub : deriv (critical (n + 1)) c - 1 = 2 * critical n c * deriv (critical n) c := by
    rw [param_succ c n]
    ring
  rw [hsub, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖critical n c‖ * ‖deriv (critical n) c‖
      ≤ 2 * ‖critical n c‖ * (4 / R) := mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = (8 / R) * ‖critical n c‖ := by ring

/-- **Universal `R`-independent `(1 / 2, 3 / 2)` derivative and partial-sum pinch at every deep return on `interior M`:** -/
public theorem interior_deep_return_deriv_and_sum_universal_pinch {c : ℂ} {R : ℝ} {n : ℕ}
    (s : InfiniteReturns c) (hR : 0 < R) (hball : ball c R ⊆ M) (hdeep : ‖critical n c‖ < R / 16) :
    1 / 2 < ‖deriv (critical (n + 1)) c‖ ∧
    ‖deriv (critical (n + 1)) c‖ < 3 / 2 ∧
    1 / (2 * ‖dyn c (n + 1)‖) < ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ ∧
    ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ < 3 / (2 * ‖dyn c (n + 1)‖) := by
  have hdiff : ‖deriv (critical (n + 1)) c - 1‖ < 1 / 2 := by
    have h1 := deriv_critical_succ_sub_one_le_of_interior n hR hball
    have h2 : (8 / R) * ‖critical n c‖ < (8 / R) * (R / 16) :=
      mul_lt_mul_of_pos_left hdeep (by positivity)
    have h3 : (8 / R) * (R / 16) = 1 / 2 := by field_simp [hR.ne']; ring
    linarith
  have hlow : 1 / 2 < ‖deriv (critical (n + 1)) c‖ := by
    have htri := norm_sub_le (deriv (critical (n + 1)) c) (deriv (critical (n + 1)) c - 1)
    have h1 : deriv (critical (n + 1)) c - (deriv (critical (n + 1)) c - 1) = (1 : ℂ) := by ring
    rw [h1, norm_one] at htri
    linarith
  have hup : ‖deriv (critical (n + 1)) c‖ < 3 / 2 := by
    have htri := norm_add_le (1 : ℂ) (deriv (critical (n + 1)) c - 1)
    have h1 : (1 : ℂ) + (deriv (critical (n + 1)) c - 1) = deriv (critical (n + 1)) c := by ring
    rw [h1, norm_one] at htri
    linarith
  have hd_ne : dyn c (n + 1) ≠ 0 := s.nonzero (n + 1)
  have hd_pos : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr hd_ne
  have hratio : ‖∑ j ∈ Finset.range (n + 2), (dyn c j)⁻¹‖ =
      ‖deriv (critical (n + 1)) c‖ / ‖dyn c (n + 1)‖ := by
    rw [← norm_div, ratio_up_to hd_ne]
  rw [hratio]
  refine ⟨hlow, hup, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) hd_pos]
    nlinarith
  · rw [div_lt_div_iff₀ hd_pos (by positivity)]
    nlinarith

/-- **All-`n` polynomial partial-sum cap on `interior M` (eliminating `SlowRate`'s `exp(ε · n^(2/3))` factor):** -/
public theorem interior_all_n_sum_inv_dyn_le_optimal {c : ℂ} {R : ℝ}
    (s : InfiniteReturns c) (hR : 0 < R) (hball : ball c R ⊆ M) (n : ℕ) :
    ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤ (4 / R) * ((n : ℝ) + 1) ^ Optimal.exponent ∧
    ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤ (4 / R) * ((n : ℝ) + 1) ^ (3 : ℕ) := by
  have hd_ne : dyn c n ≠ 0 := s.nonzero n
  have hratio : ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ =
      ‖(dyn c n)⁻¹‖ * ‖deriv (critical n) c‖ := by
    rw [← norm_mul, mul_comm, ← div_eq_mul_inv, ratio_up_to hd_ne]
  have hcap : ‖deriv (critical n) c‖ ≤ 4 / R := CenterCount.interior_cap hball hR n
  have hopt : ‖(dyn c n)⁻¹‖ ≤ ((n : ℝ) + 1) ^ Optimal.exponent := Optimal.returns s n
  have h1 : ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ≤ (4 / R) * ((n : ℝ) + 1) ^ Optimal.exponent := by
    rw [hratio]
    calc ‖(dyn c n)⁻¹‖ * ‖deriv (critical n) c‖
        ≤ ((n : ℝ) + 1) ^ Optimal.exponent * (4 / R) :=
          mul_le_mul hopt hcap (norm_nonneg _) (by positivity)
      _ = (4 / R) * ((n : ℝ) + 1) ^ Optimal.exponent := mul_comm _ _
  have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow : ((n : ℝ) + 1) ^ Optimal.exponent ≤ ((n : ℝ) + 1) ^ (3 : ℕ) := by
    calc ((n : ℝ) + 1) ^ Optimal.exponent
        ≤ ((n : ℝ) + 1) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase Optimal.exponent_lt.le
      _ = ((n : ℝ) + 1) ^ (3 : ℕ) := by norm_cast
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))⟩

/-- **Frequent deep returns on `hidden` with `deriv (critical (n + 1)) c` arbitrarily close to `1`:** -/
public theorem hidden_frequently_deriv_succ_close_to_one {c : ℂ}
    (s : InfiniteReturns c) (hh : c ∈ hidden) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop,
      ‖critical n c‖ < δ ∧ ‖deriv (critical (n + 1)) c - 1‖ < ε := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hh.1
  have hsubM : ball c R ⊆ M := hball.trans interior_subset
  have hmin : 0 < min δ (ε * R / 8) := lt_min hδ (by positivity)
  refine (infiniteReturns_frequently_small_critical s hmin).mono fun n hn ↦ ?_
  have hlt_δ : ‖critical n c‖ < δ := lt_of_lt_of_le hn (min_le_left _ _)
  have hlt_ε : ‖critical n c‖ < ε * R / 8 := lt_of_lt_of_le hn (min_le_right _ _)
  have h1 := deriv_critical_succ_sub_one_le_of_interior n hR hsubM
  have h2 : (8 / R) * ‖critical n c‖ < (8 / R) * (ε * R / 8) :=
    mul_lt_mul_of_pos_left hlt_ε (by positivity)
  have h3 : (8 / R) * (ε * R / 8) = ε := by field_simp [hR.ne']
  exact ⟨hlt_δ, by linarith⟩

/-- **Interior deep-return `¬Return.Pass c (n + 1)` dichotomy (eliminating `deriv = 0` and bounding `‖deriv‖` via `4 / R`):** -/
public theorem interior_deep_return_not_return_pass_dichotomy {c : ℂ} {R : ℝ} {n : ℕ}
    (s : InfiniteReturns c) (hR : 0 < R) (hball : ball c R ⊆ M)
    (hdeep : ‖critical n c‖ < R / 16) (hnp : ¬Return.Pass c (n + 1)) :
    (∃ k < n + 1,
      ‖dyn c (n + 1)‖ * ‖critical k c‖ ≤ 2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖) ∨
    (∃ k < n + 1,
      ‖dyn c (k + 1)‖ < (512 / R ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖) := by
  obtain ⟨hlow, _, hne⟩ := deriv_critical_succ_pinch_of_interior hR hball hdeep
  rcases not_return_pass_explicit_tri_dichotomy s hnp with h0 | ⟨_, k, hk, hdyn⟩ | ⟨_, k, hk, hder⟩
  · exact (hne h0).elim
  · left
    refine ⟨k, hk, ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using hdyn
  · right
    refine ⟨k, hk, ?_⟩
    have hcap_k : ‖deriv (critical k) c‖ ≤ 4 / R := CenterCount.interior_cap hball hR k
    have hsq_k : ‖deriv (critical k) c‖ ^ 2 ≤ 16 / R ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hcap_k 2
      have h2 : (4 / R) ^ 2 = 16 / R ^ 2 := by ring
      linarith
    have hsq_low : (1 / 4 : ℝ) < ‖deriv (critical (n + 1)) c‖ ^ 2 := by nlinarith
    have hd_pos : 0 < ‖dyn c (k + 1)‖ := norm_pos_iff.mpr (s.nonzero (k + 1))
    have hlhs : ‖dyn c (k + 1)‖ * (1 / 4 : ℝ) < ‖dyn c (k + 1)‖ * ‖deriv (critical (n + 1)) c‖ ^ 2 :=
      mul_lt_mul_of_pos_left hsq_low hd_pos
    have hrhs : 8 * (((n + 1 : ℕ) : ℝ)) * ‖dyn c (n + 2)‖ * ‖deriv (critical k) c‖ ^ 2 ≤
        8 * (((n + 1 : ℕ) : ℝ)) * ‖dyn c (n + 2)‖ * (16 / R ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_k (by positivity)
    have hcomb : ‖dyn c (k + 1)‖ * (1 / 4 : ℝ) <
        8 * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ * (16 / R ^ 2) := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hrhs hder
      linarith
    have halg : 4 * (8 * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ * (16 / R ^ 2)) =
        (512 / R ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ := by ring
    linarith

/-- **Unconditional zero-area theorem for the interior deep-return elementary-dominance sub-locus:** -/
public theorem infiniteReturns_interior_deep_return_elementary_pass_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ R > 0, ball c R ⊆ M ∧ ∃ K > 0,
        ∃ᶠ n : ℕ in atTop,
          ‖critical n c‖ < R / 16 ∧
          ‖dyn c (n + 2)‖ ≤ K ∧
          (∀ k < n + 1,
            2 * ((n : ℝ) + 1) * ‖critical (n + 1) c‖ * ‖dyn c k‖ < ‖dyn c (n + 1)‖ * ‖critical k c‖) ∧
          (∀ k < n + 1,
            (512 / R ^ 2) * ((n : ℝ) + 1) * ‖dyn c (n + 2)‖ ≤ ‖dyn c (k + 1)‖)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  obtain ⟨s, R, hR, hball, K, hK, hfreq⟩ := hc
  refine ⟨s.exceptional_mem.1, Return.from_returns hK ?_⟩
  have hfreq_succ : ∃ᶠ i : ℕ in atTop, Return.Pass c i ∧ ‖dyn c (i + 1)‖ ≤ K := by
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro N
    obtain ⟨n, hn, hdeep, hdynK, hcrit_dom, hder_dom⟩ := hfreq N
    refine ⟨n + 1, by omega, ?_, hdynK⟩
    by_contra hnp
    rcases interior_deep_return_not_return_pass_dichotomy s hR hball hdeep hnp with
      ⟨k, hk, hle⟩ | ⟨k, hk, hlt⟩
    · exact (hcrit_dom k hk).not_ge hle
    · exact (hder_dom k hk).not_gt hlt
  exact hfreq_succ

end
end MandelbrotArea.Periods
