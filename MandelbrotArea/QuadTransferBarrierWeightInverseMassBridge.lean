module

public import MandelbrotArea.QuadTransferAnnularBarrierLogBridge
public import MandelbrotArea.SurgeryBarrierChart
public import MandelbrotArea.InverseMass

/-!
# Pass 51: Conformal-Score Weighted Barrier Lower Bound & Half-A `InverseMass` / Pigeonhole Bounds

This module pushes both halves of `infiniteReturns_dichotomy_v7` further using only prebuilt
`.olean` modules:

- **Unconditional conformal-score × `√ratio` barrier lower bound (`SurgeryBarrierChart`):**
  1. `barrier_cost_ge_score_sqrt_ratio`: for every `c ∉ attracting`, `n`, `B`, and
     `V ∈ Surgery.Barrier.roots c n B`,
     `Real.sqrt (dist c (central V).val * jac V) * ((n / period V : ℕ) * Real.sqrt (ratio c n B V)) ≤ cost n B V`.
  2. `barrier_total_ge_weighted_sum`: summing over `V ∈ Surgery.Barrier.roots c n B` bounds
     `Surgery.Barrier.total c n B` from below by the conformal-score-weighted `√ratio` sum.
  3. `barrier_root_small_score_of_total_lt_ratio_sum`: if `total c n B` is strictly smaller
     than `t` times the `√ratio` sum (`0 < t`), then there exists `V ∈ roots c n B` with
     `dist c (central V).val * jac V < t ^ 2` (hence `score c V < t ^ 4`).
- **Half B (`inf_m ‖dyn c m‖ = 0`) × `Surgery.Barrier.chart`:**
  4. `low_barrier_chart_of_sublog_total_of_inf_dyn_zero`: along `Low c C (n + 1)` (`1 ≤ C`),
     whenever `2 * total c (n + 1) B < t * Real.log (B / ‖dyn c (n + 1)‖)`, there exists
     `V ∈ roots c (n + 1) B` with `score c V < t ^ 4` and an explicit conformal chart
     `Distortion.Chart c V (1 / (4 * t ^ 2)) (16 * π)`.
  5. `infiniteReturns_inf_dyn_zero_sublog_barrier_null`: conditional planar zero-area criterion
     for Half-B parameters with frequently sub-logarithmic `Surgery.Barrier.total c (n + 1) B`.
- **Half A (`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`) × `InverseMass` & Pigeonhole:**
  6. `infiniteReturns_halfA_inverse_mass_card`: directly from `InverseMass.inverse_mass`
     (cancelling `r`!), there is a universal `C₁ > 0` such that for every `InfiniteReturns c`
     in Half A and every `δ > 0`, some radius `r ∈ (0, δ]` admits `I : Finset ℕ` with
     `C₁ * η < I.card`, `C₁ * 2 * r < ∑ i ∈ I, ‖(dyn c i)⁻¹‖`, and every `i ∈ I` having
     `Eligible c i`, `‖critical i c‖ ≤ r`, and `η / (2 * r) ≤ ‖dyn c i‖`.
  7. `infiniteReturns_halfA_late_annular_pigeonhole`: upgrades Pass 50's late dyadic annular
     multiplicity by pigeonhole — in every such late dyadic annulus `(ρ / 2, ρ]`, there exists
     an explicit `i ∈ J` with `N ≤ i`, `Eligible c i`, `ρ / 2 < ‖critical i c‖ ≤ ρ`,
     `η / (2 * ρ) ≤ ‖dyn c i‖`, AND `‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀`.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Recurrence Renorm.Contraction

/-- **Unconditional pointwise barrier-cost lower bound:**
For every `c ∉ attracting` and `V ∈ Surgery.Barrier.roots c n B`,
`√(dist c (central V).val * jac V) * ((n / period V) * √(ratio c n B V)) ≤ cost n B V`. -/
public theorem barrier_cost_ge_score_sqrt_ratio {c : ℂ} {n : ℕ} {B : ℝ} {V : ↑components}
    (hout : c ∉ attracting) (hV : V ∈ Surgery.Barrier.roots c n B) :
    Real.sqrt (dist c (central V).val * jac V) *
        (((n / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c n B V)) ≤
      Surgery.Barrier.cost n B V := by
  have hprod_pos : 0 < dist c (central V).val * jac V :=
    mul_pos (center_dist_pos hout V) (jac_pos V)
  have ht_pos : 0 < Real.sqrt (dist c (central V).val * jac V) :=
    Real.sqrt_pos.mpr hprod_pos
  have ht_sq : (Real.sqrt (dist c (central V).val * jac V)) ^ 2 ≤
      dist c (central V).val * jac V :=
    (Real.sq_sqrt hprod_pos.le).le
  exact Surgery.Barrier.weighted hout ht_pos hV ht_sq

/-- **Unconditional summed conformal-score × `√ratio` lower bound on `Surgery.Barrier.total`:** -/
public theorem barrier_total_ge_weighted_sum {c : ℂ} {n : ℕ} {B : ℝ}
    (hout : c ∉ attracting) :
    ∑ V ∈ Surgery.Barrier.roots c n B,
        Real.sqrt (dist c (central V).val * jac V) *
          (((n / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c n B V)) ≤
      Surgery.Barrier.total c n B := by
  unfold Surgery.Barrier.total
  exact Finset.sum_le_sum fun V hV ↦ barrier_cost_ge_score_sqrt_ratio hout hV

/-- **Unconditional small-score extraction from `total < t * (√ratio sum)`:**
If `0 < t` and `Surgery.Barrier.total c n B` is strictly less than `t` times the weighted
`√ratio` sum over `roots c n B`, then some `V ∈ roots c n B` satisfies
`dist c (central V).val * jac V < t ^ 2` and `score c V < t ^ 4`. -/
public theorem barrier_root_small_score_of_total_lt_ratio_sum {c : ℂ} {n : ℕ} {B t : ℝ}
    (hout : c ∉ attracting) (ht : 0 < t)
    (hlt : Surgery.Barrier.total c n B <
      t * ∑ V ∈ Surgery.Barrier.roots c n B,
        (((n / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c n B V))) :
    ∃ V ∈ Surgery.Barrier.roots c n B,
      dist c (central V).val * jac V < t ^ 2 ∧ score c V < t ^ 4 := by
  by_contra hall
  push Not at hall
  have hge : t * ∑ V ∈ Surgery.Barrier.roots c n B,
        (((n / period V : ℕ) : ℝ) * Real.sqrt (Surgery.Barrier.ratio c n B V)) ≤
      Surgery.Barrier.total c n B := by
    rw [Finset.mul_sum]
    unfold Surgery.Barrier.total
    refine Finset.sum_le_sum fun V hV ↦ ?_
    have hV_ge : t ^ 2 ≤ dist c (central V).val * jac V := by
      by_contra hlt_dj
      push Not at hlt_dj
      have hnn : 0 ≤ dist c (central V).val * jac V :=
        mul_nonneg dist_nonneg (jac_pos V).le
      have hsc : score c V < t ^ 4 := by
        unfold score
        have hsq := pow_lt_pow_left₀ hlt_dj hnn (by decide : 2 ≠ 0)
        linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring]
      exact (hall V hV hlt_dj).not_gt hsc
    exact Surgery.Barrier.weighted hout ht hV hV_ge
  exact hlt.not_ge hge

/-- **Half B × `Surgery.Barrier.chart`:** Along `Low c C (n + 1)` (`1 ≤ C`), whenever
`2 * total c (n + 1) B < t * Real.log (B / ‖dyn c (n + 1)‖)`, there exists
`V ∈ Surgery.Barrier.roots c (n + 1) B` with `dist c (central V).val * jac V < t ^ 2`,
`score c V < t ^ 4`, and `Distortion.Chart c V (1 / (4 * t ^ 2)) (16 * π)`. -/
public theorem low_barrier_chart_of_sublog_total_of_inf_dyn_zero
    {c : ℂ} {C B t : ℝ} (s : InfiniteReturns c) (hC : 1 ≤ C) (hB : 0 < B) (ht : 0 < t)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      2 * Surgery.Barrier.total c (n + 1) B < t * Real.log (B / ‖dyn c (n + 1)‖) →
        ∃ V ∈ Surgery.Barrier.roots c (n + 1) B,
          dist c (central V).val * jac V < t ^ 2 ∧
          score c V < t ^ 4 ∧
          Distortion.Chart c V (1 / (4 * t ^ 2)) (16 * π) := by
  filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC hB hinf] with n hdyn hlow hsub
  have hltB : ‖dyn c (n + 1)‖ < B := hdyn hlow
  obtain ⟨V, hV, hdj⟩ :=
    Surgery.Barrier.contact s.exceptional_mem.2 (Nat.succ_pos n) hltB ht hsub
  have hnn : 0 ≤ dist c (central V).val * jac V :=
    mul_nonneg dist_nonneg (jac_pos V).le
  have hsc : score c V < t ^ 4 := by
    unfold score
    have hsq := pow_lt_pow_left₀ hdj hnn (by decide : 2 ≠ 0)
    linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring]
  exact ⟨V, hV, hdj, hsc, Surgery.chart_at_center s.exceptional_mem.2 (sq_pos_of_pos ht) hdj.le⟩

/-- **Conditional planar zero-area criterion (Half B, sub-logarithmic barrier total):** -/
public theorem infiniteReturns_inf_dyn_zero_sublog_barrier_null
    {C B t : ℝ} (hC : 1 ≤ C) (hB : 0 < B) (ht : 0 < t) :
    volume {c : ℂ | InfiniteReturns c ∧
      (∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧
        2 * Surgery.Barrier.total c (n + 1) B < t * Real.log (B / ‖dyn c (n + 1)‖)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  rcases hc with ⟨hs, hinf, hfreq⟩
  refine ⟨hs.exceptional_mem.1, ?_⟩
  by_contra hnot
  obtain ⟨n, ⟨hlow, hlt⟩, hge⟩ :=
    (hfreq.and_eventually
      (low_barrier_total_log_growth_of_inf_dyn_zero_of_not_ample hs hnot hinf hC ht hB)).exists
  exact hlt.not_ge (hge hlow)

/-- **Half A × `InverseMass.inverse_mass` (radius-cancelling multiplicity):**
There is a universal `C₁ > 0` such that for every `InfiniteReturns c` in Half A
(`∀ m, η ≤ ‖dyn c m‖`, `0 < η`) and every `δ > 0`, there exists `r ∈ (0, δ]` and
`I : Finset ℕ` with `C₁ * η < I.card` and `2 * C₁ * r < ∑ i ∈ I, ‖(dyn c i)⁻¹‖` where every
`i ∈ I` satisfies `Eligible c i`, `‖critical i c‖ ≤ r`, and `η / (2 * r) ≤ ‖dyn c i‖`. -/
public theorem infiniteReturns_halfA_inverse_mass_card :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {c : ℂ} {η : ℝ},
      InfiniteReturns c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
      ∀ δ : ℝ, 0 < δ →
        ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∃ I : Finset ℕ,
          C₁ * η < (I.card : ℝ) ∧
          2 * C₁ * r < ∑ i ∈ I, ‖(dyn c i)⁻¹‖ ∧
          ∀ i ∈ I, Eligible c i ∧ ‖critical i c‖ ≤ r ∧ η / (2 * r) ≤ ‖dyn c i‖ := by
  obtain ⟨C, hC, him⟩ := inverse_mass
  refine ⟨C / 2, half_pos hC, fun {c η} s hη hlower δ hδ ↦ ?_⟩
  obtain ⟨r, hr, hrδ, I, hI, hsum⟩ := him c s δ hδ
  have hdyn_i : ∀ i ∈ I, η / (2 * r) ≤ ‖dyn c i‖ := by
    intro i hi
    have hcrit_ne : critical i c ≠ 0 := s.no_center i
    have h1 := halfA_dyn_lower_of_critical hlower hcrit_ne
    have h2 : η / (2 * r) ≤ η / (2 * ‖critical i c‖) := by
      apply div_le_div_of_nonneg_left hη.le
      · have : 0 < ‖critical i c‖ := norm_pos_iff.mpr hcrit_ne
        positivity
      · linarith [(hI i hi).2]
    exact h2.trans h1
  have hcard : (C / 2) * η < (I.card : ℝ) := by
    have hle : ∑ i ∈ I, ‖(dyn c i)⁻¹‖ ≤ (I.card : ℝ) * (2 * r / η) := by
      calc
        ∑ i ∈ I, ‖(dyn c i)⁻¹‖
            ≤ ∑ _i ∈ I, (2 * r / η) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [norm_inv]
              have hinv := inv_anti₀ (by positivity : 0 < η / (2 * r)) (hdyn_i i hi)
              simpa [inv_div] using hinv
        _ = (I.card : ℝ) * (2 * r / η) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlt : C * r < (I.card : ℝ) * (2 * r / η) := hsum.trans_le hle
    have hmul : C * r * (η / (2 * r)) < (I.card : ℝ) * (2 * r / η) * (η / (2 * r)) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have hL : C * r * (η / (2 * r)) = (C / 2) * η := by field_simp [hr.ne']
    have hR : (I.card : ℝ) * (2 * r / η) * (η / (2 * r)) = (I.card : ℝ) := by
      field_simp [hr.ne', hη.ne']
    linarith
  have h2C : 2 * (C / 2) * r = C * r := by ring
  refine ⟨r, hr, hrδ, I, hcard, by linarith, fun i hi ↦ ⟨(hI i hi).1, (hI i hi).2, hdyn_i i hi⟩⟩

/-- **Half A × Late Dyadic Annular Pigeonhole:**
Upgrades Pass 50's `infiniteReturns_halfA_late_annular_eligible_card` by pigeonhole:
in every late dyadic annulus `(ρ / 2, ρ]`, there exists an explicit `i ∈ J` with `N ≤ i`,
`Eligible c i`, `ρ / 2 < ‖critical i c‖ ≤ ρ`, `η / (2 * ρ) ≤ ‖dyn c i‖`, AND
`‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀`. -/
public theorem infiniteReturns_halfA_late_annular_pigeonhole :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {c : ℂ} {η : ℝ},
      InfiniteReturns c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
      ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ J : Finset ℕ,
          C₀ * η < (J.card : ℝ) ∧
          ∃ i ∈ J, N ≤ i ∧ Eligible c i ∧ ρ / 2 < ‖critical i c‖ ∧
            ‖critical i c‖ ≤ ρ ∧ η / (2 * ρ) ≤ ‖dyn c i‖ ∧
            ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ := by
  obtain ⟨C₀, hC₀, hann⟩ := annular_mass
  refine ⟨C₀, hC₀, fun {c η} s hη hlower N {δ} hδ ↦ ?_⟩
  obtain ⟨r, hr, hrδ, havoid⟩ := avoid_finite s hδ (Finset.range N)
  obtain ⟨ρ, hρ, hρr, J, hJ, hsum⟩ := hann c s r hr
  have hcard : C₀ * η < (J.card : ℝ) := by
    have hle : ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖ ≤ (J.card : ℝ) * η⁻¹ := by
      calc
        ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖
            ≤ ∑ _i ∈ J, η⁻¹ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_inv]
              exact inv_anti₀ hη (hlower (i + 1))
        _ = (J.card : ℝ) * η⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_lt_mul_of_pos_right (hsum.trans_le hle) hη
    rwa [mul_assoc, inv_mul_cancel₀ hη.ne', mul_one] at hmul
  have hJne : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hcard
    exact (mul_pos hC₀ hη).not_ge hcard.le
  have hcard_pos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJne.card_pos
  have hex : ∃ i ∈ J, C₀ / (J.card : ℝ) < ‖(dyn c (i + 1))⁻¹‖ := by
    by_contra hall
    push Not at hall
    have hle : ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖ ≤ C₀ := by
      calc
        ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖
            ≤ ∑ _i ∈ J, C₀ / (J.card : ℝ) := Finset.sum_le_sum hall
        _ = (J.card : ℝ) * (C₀ / (J.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = C₀ := mul_div_cancel₀ C₀ hcard_pos.ne'
    exact hsum.not_ge hle
  obtain ⟨i, hiJ, hi_gt⟩ := hex
  obtain ⟨hel, hlo, hhi⟩ := hJ i hiJ
  have hge : N ≤ i := by
    by_contra hlt
    have hmem : i ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)
    exact (havoid i hmem).not_ge (hhi.trans hρr)
  have hcrit_ne : critical i c ≠ 0 := norm_pos_iff.mp (lt_trans (half_pos hρ) hlo)
  have hdyn_lb : η / (2 * ρ) ≤ ‖dyn c i‖ := by
    have h1 := halfA_dyn_lower_of_critical hlower hcrit_ne
    have h2 : η / (2 * ρ) ≤ η / (2 * ‖critical i c‖) := by
      apply div_le_div_of_nonneg_left hη.le
      · have : 0 < ‖critical i c‖ := norm_pos_iff.mpr hcrit_ne
        positivity
      · linarith
    exact h2.trans h1
  have hdyn_ub : ‖dyn c (i + 1)‖ < (J.card : ℝ) / C₀ := by
    rw [norm_inv] at hi_gt
    have hdn_pos : 0 < ‖dyn c (i + 1)‖ := norm_pos_iff.mpr (s.nonzero (i + 1))
    have hinv := inv_strictAnti₀ (by positivity : 0 < C₀ / (J.card : ℝ)) hi_gt
    simpa [inv_div, inv_inv] using hinv
  exact ⟨ρ, hρ, hρr.trans hrδ, J, hcard, i, hiJ, hge, hel, hlo, hhi, hdyn_lb, hdyn_ub⟩

end
end MandelbrotArea.Periods
