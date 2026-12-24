module

public import MandelbrotArea.QuadTransferPointwiseOscillationOptimalBridge
public import MandelbrotArea.AnnularMass
public import MandelbrotArea.SurgeryBarrierLog

/-!
# Pass 50: Half-A Dyadic Annular Multiplicity (`AnnularMass`) & Half-B Logarithmic Barrier-Ratio Divergence (`SurgeryBarrierLog`)

This module advances both halves of `infiniteReturns_not_ample_dichotomy_v6` using only prebuilt
`.olean` modules — and notably **removes `¬Ample c` completely** from all six theorems below:

- **Half A (`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`) × `AnnularMass.annular_mass`:**
  1. `infiniteReturns_halfA_annular_eligible_card`: there is a universal constant `C₀ > 0` such
     that for EVERY `InfiniteReturns c` in Half A (`∀ m, η ≤ ‖dyn c m‖`) and EVERY `δ > 0`,
     there is a dyadic annulus `(ρ / 2, ρ]` (`0 < ρ ≤ δ`) containing a finite set `J : Finset ℕ`
     of **strictly more than `C₀ * η` distinct `Eligible` return times**, every one of which
     satisfies `ρ / 2 < ‖critical i c‖ ≤ ρ` AND `η / (2 * ρ) ≤ ‖dyn c i‖`.
  2. `infiniteReturns_halfA_late_annular_eligible_card`: upgrades (1) to avoid any prescribed
     initial segment `Finset.range N` (so every `i ∈ J` satisfies `N ≤ i`) via
     `ComplexDivergence.avoid_finite`.
- **Half B (`inf_m ‖dyn c m‖ = 0`) × `Surgery.Barrier.logarithmic` + `Optimal.returns`:**
  3. `low_barrier_log_ratio_sum_unbounded_of_inf_dyn_zero`: unconditionally (without `¬Ample c`!),
     along `Low c C (n + 1)` (`1 ≤ C`), the weighted square-root-ratio sum
     `∑ V ∈ Surgery.Barrier.roots c (n + 1) B, ((n + 1) / period V) * √(ratio c (n + 1) B V)`
     diverges to `+∞`.
  4. `low_barrier_roots_nonempty_unconditional_of_inf_dyn_zero`: as an immediate corollary,
     `(Surgery.Barrier.roots c (n + 1) B).Nonempty` holds eventually along `Low c C (n + 1)`
     for **every** `B > 0` (strengthening Pass 45's `1 ≤ B` + `¬Ample c` theorem to all
     `B > 0` and without `¬Ample c`!).
  5. `infiniteReturns_log_drop_poly_upper`: `Optimal.returns` bounds the logarithmic drop
     `Real.log (B / ‖dyn c (n + 1)‖) ≤ Real.log B + Optimal.exponent * Real.log ((n : ℝ) + 2)`
     for every `InfiniteReturns c`, `B > 0`, `n : ℕ`.
  6. `infiniteReturns_dichotomy_v7`: **unconditional pointwise** exhaustive dichotomy on
     `InfiniteReturns c` alone (no `¬Ample c` needed!) combining Half A's late dyadic annular
     multiplicity with Half B's diverging weighted `√ratio` sum and all-`B > 0` nonempty
     `Surgery.Barrier.roots`.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Recurrence Renorm.Contraction

/-- **Half A × `AnnularMass` (universal dyadic multiplicity):**
There is a universal constant `C₀ > 0` such that for every `InfiniteReturns c` with
`∀ m, η ≤ ‖dyn c m‖` (`0 < η`) and every `δ > 0`, some dyadic annulus `(ρ / 2, ρ]`
(`0 < ρ ≤ δ`) contains a `Finset ℕ` `J` with `C₀ * η < J.card` such that every `i ∈ J`
has `Eligible c i`, `ρ / 2 < ‖critical i c‖ ≤ ρ`, and `η / (2 * ρ) ≤ ‖dyn c i‖`. -/
public theorem infiniteReturns_halfA_annular_eligible_card :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {c : ℂ} {η : ℝ},
      InfiniteReturns c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
      ∀ δ : ℝ, 0 < δ →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ J : Finset ℕ,
          C₀ * η < (J.card : ℝ) ∧
          ∀ i ∈ J, Eligible c i ∧ ρ / 2 < ‖critical i c‖ ∧
            ‖critical i c‖ ≤ ρ ∧ η / (2 * ρ) ≤ ‖dyn c i‖ := by
  obtain ⟨C₀, hC₀, hann⟩ := annular_mass
  refine ⟨C₀, hC₀, fun {c η} s hη hlower δ hδ ↦ ?_⟩
  obtain ⟨ρ, hρ, hρδ, J, hJ, hsum⟩ := hann c s δ hδ
  have hcard : C₀ * η < (J.card : ℝ) := by
    have hle : ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖ ≤ (J.card : ℝ) * η⁻¹ := by
      calc
        ∑ i ∈ J, ‖(dyn c (i + 1))⁻¹‖
            ≤ ∑ _i ∈ J, η⁻¹ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_inv]
              exact inv_anti₀ hη (hlower (i + 1))
        _ = (J.card : ℝ) * η⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlt : C₀ < (J.card : ℝ) * η⁻¹ := hsum.trans_le hle
    have hmul := mul_lt_mul_of_pos_right hlt hη
    rwa [mul_assoc, inv_mul_cancel₀ hη.ne', mul_one] at hmul
  refine ⟨ρ, hρ, hρδ, J, hcard, fun i hi ↦ ?_⟩
  obtain ⟨hel, hlo, hhi⟩ := hJ i hi
  have hcrit_ne : critical i c ≠ 0 :=
    norm_pos_iff.mp (lt_trans (half_pos hρ) hlo)
  have hdyn_lb : η / (2 * ρ) ≤ ‖dyn c i‖ := by
    have h1 := halfA_dyn_lower_of_critical hlower hcrit_ne
    have h2 : η / (2 * ρ) ≤ η / (2 * ‖critical i c‖) := by
      apply div_le_div_of_nonneg_left hη.le
      · have : 0 < ‖critical i c‖ := norm_pos_iff.mpr hcrit_ne
        positivity
      · linarith
    exact h2.trans h1
  exact ⟨hel, hlo, hhi, hdyn_lb⟩

/-- **Half A × `AnnularMass` (late dyadic multiplicity):**
Same as `infiniteReturns_halfA_annular_eligible_card`, additionally guaranteeing `N ≤ i` for
every `i ∈ J` by shrinking `δ` via `ComplexDivergence.avoid_finite`. -/
public theorem infiniteReturns_halfA_late_annular_eligible_card :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {c : ℂ} {η : ℝ},
      InfiniteReturns c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
      ∀ (N : ℕ) {δ : ℝ}, 0 < δ →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ J : Finset ℕ,
          C₀ * η < (J.card : ℝ) ∧
          ∀ i ∈ J, N ≤ i ∧ Eligible c i ∧ ρ / 2 < ‖critical i c‖ ∧
            ‖critical i c‖ ≤ ρ ∧ η / (2 * ρ) ≤ ‖dyn c i‖ := by
  obtain ⟨C₀, hC₀, hann⟩ := infiniteReturns_halfA_annular_eligible_card
  refine ⟨C₀, hC₀, fun {c η} s hη hlower N {δ} hδ ↦ ?_⟩
  obtain ⟨r, hr, hrδ, havoid⟩ := avoid_finite s hδ (Finset.range N)
  obtain ⟨ρ, hρ, hρr, J, hcard, hJ⟩ := hann s hη hlower r hr
  refine ⟨ρ, hρ, hρr.trans hrδ, J, hcard, fun i hi ↦ ?_⟩
  obtain ⟨hel, hlo, hhi, hdyn⟩ := hJ i hi
  have hge : N ≤ i := by
    by_contra hlt
    have hmem : i ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)
    exact (havoid i hmem).not_ge (hhi.trans hρr)
  exact ⟨hge, hel, hlo, hhi, hdyn⟩

/-- **Half B × `Surgery.Barrier.logarithmic` (unconditional, no `¬Ample c` needed!):**
Along `Low c C (n + 1)` (`1 ≤ C`), for any `B > 0`, the weighted square-root-ratio sum over
`Surgery.Barrier.roots c (n + 1) B` diverges to `+∞`. -/
public theorem low_barrier_log_ratio_sum_unbounded_of_inf_dyn_zero
    {c : ℂ} {C B M : ℝ} (s : InfiniteReturns c) (hC : 1 ≤ C) (hB : 0 < B)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      M < ∑ V ∈ Surgery.Barrier.roots c (n + 1) B,
        (((n + 1) / period V : ℕ) : ℝ) *
          Real.sqrt (Surgery.Barrier.ratio c (n + 1) B V) := by
  let K : ℝ := max 1 (2 * M + 2)
  let ε : ℝ := min B (B * Real.exp (-K))
  have hε : 0 < ε := lt_min hB (mul_pos hB (Real.exp_pos _))
  filter_upwards [low_dyn_tendsto_zero_of_inf_dyn_zero hC hε hinf] with n hdyn hlow
  have hltε : ‖dyn c (n + 1)‖ < ε := hdyn hlow
  have hltB : ‖dyn c (n + 1)‖ < B := lt_of_lt_of_le hltε (min_le_left _ _)
  have hltE : ‖dyn c (n + 1)‖ < B * Real.exp (-K) := lt_of_lt_of_le hltε (min_le_right _ _)
  have hdn_pos : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr (s.nonzero (n + 1))
  have hlog := Surgery.Barrier.logarithmic s.exceptional_mem.2 (Nat.succ_pos n) hltB
  have hratio_gt : Real.exp K < B / ‖dyn c (n + 1)‖ := by
    rw [lt_div_iff₀ hdn_pos]
    have hmul := mul_lt_mul_of_pos_right hltE (Real.exp_pos K)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith
  have hK_lt : K < Real.log (B / ‖dyn c (n + 1)‖) := by
    have := Real.log_lt_log (Real.exp_pos K) hratio_gt
    rwa [Real.log_exp] at this
  have h2M : 2 * M < K := lt_of_lt_of_le (by linarith) (le_max_right 1 (2 * M + 2))
  linarith

/-- **Half B (all `B > 0`, unconditional without `¬Ample c`!):**
Along `Low c C (n + 1)` (`1 ≤ C`), `(Surgery.Barrier.roots c (n + 1) B).Nonempty` holds
eventually for **every** `B > 0`. -/
public theorem low_barrier_roots_nonempty_unconditional_of_inf_dyn_zero
    {c : ℂ} {C B : ℝ} (s : InfiniteReturns c) (hC : 1 ≤ C) (hB : 0 < B)
    (hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      (Surgery.Barrier.roots c (n + 1) B).Nonempty := by
  filter_upwards [low_barrier_log_ratio_sum_unbounded_of_inf_dyn_zero s hC hB hinf (M := 0)]
    with n hsum hlow
  have hpos := hsum hlow
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Finset.sum_empty] at hpos
  exact lt_irrefl 0 hpos

/-- **Unconditional logarithmic-drop upper bound via `Optimal.returns`:**
For every `InfiniteReturns c`, `B > 0`, and `n : ℕ`,
`Real.log (B / ‖dyn c (n + 1)‖) ≤ Real.log B + Optimal.exponent * Real.log ((n : ℝ) + 2)`. -/
public theorem infiniteReturns_log_drop_poly_upper {c : ℂ} {B : ℝ}
    (s : InfiniteReturns c) (hB : 0 < B) (n : ℕ) :
    Real.log (B / ‖dyn c (n + 1)‖) ≤
      Real.log B + Optimal.exponent * Real.log ((n : ℝ) + 2) := by
  have hdn_pos : 0 < ‖dyn c (n + 1)‖ := norm_pos_iff.mpr (s.nonzero (n + 1))
  have hret := Optimal.returns s (n + 1)
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast, norm_inv] at hret
  have hle : B / ‖dyn c (n + 1)‖ ≤ B * ((n : ℝ) + 2) ^ Optimal.exponent := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hret hB.le
  have hlog := Real.log_le_log (div_pos hB hdn_pos) hle
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos hn2 _).ne', Real.log_rpow hn2] at hlog
  exact hlog

/-- **Unconditional Pointwise Exhaustive Dichotomy (v7)** on `InfiniteReturns c` alone (no
`¬Ample c` hypothesis required!):
- **Half A:** `∃ η > 0`, `∀ m, η ≤ ‖dyn c m‖`, unbounded oscillation against `Low c C n`, AND
  universal late dyadic annular multiplicity (`C₀ * η < J.card` distinct `Eligible` returns
  `≥ N` in `(ρ / 2, ρ]` with `η / (2 * ρ) ≤ ‖dyn c i‖`).
- **Half B:** `inf_m ‖dyn c m‖ = 0`, and along `Low c C (n + 1)` (`1 ≤ C`), for EVERY `B > 0`:
  the weighted `√ratio` sum over `Surgery.Barrier.roots c (n + 1) B` diverges to `+∞` and
  `(Surgery.Barrier.roots c (n + 1) B).Nonempty` holds eventually. -/
public theorem infiniteReturns_dichotomy_v7 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {c : ℂ}, InfiniteReturns c →
      (∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
        (∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M < ‖dyn c n‖) ∧
        (∀ (N : ℕ) {δ : ℝ}, 0 < δ →
          ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ∃ J : Finset ℕ,
            C₀ * η < (J.card : ℝ) ∧
            ∀ i ∈ J, N ≤ i ∧ Eligible c i ∧ ρ / 2 < ‖critical i c‖ ∧
              ‖critical i c‖ ≤ ρ ∧ η / (2 * ρ) ≤ ‖dyn c i‖)) ∨
      ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
        (∀ C B : ℝ, 1 ≤ C → 0 < B →
          (∀ M : ℝ, ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
            M < ∑ V ∈ Surgery.Barrier.roots c (n + 1) B,
              (((n + 1) / period V : ℕ) : ℝ) *
                Real.sqrt (Surgery.Barrier.ratio c (n + 1) B V)) ∧
          (∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
            (Surgery.Barrier.roots c (n + 1) B).Nonempty))) := by
  obtain ⟨C₀, hC₀, hlate⟩ := infiniteReturns_halfA_late_annular_eligible_card
  refine ⟨C₀, hC₀, fun {c} s ↦ ?_⟩
  by_cases hA : ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖
  · obtain ⟨η, hη, hlower⟩ := hA
    exact Or.inl ⟨η, hη, hlower,
      (infiniteReturns_halfA_oscillation_pointwise s hη hlower).1,
      fun N {δ} hδ ↦ hlate s hη hlower N hδ⟩
  · have hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
      intro η hη
      by_contra hall
      push Not at hall
      exact hA ⟨η, hη, hall⟩
    exact Or.inr ⟨hinf, fun C B hC hB ↦
      ⟨fun M ↦ low_barrier_log_ratio_sum_unbounded_of_inf_dyn_zero s hC hB hinf,
       low_barrier_roots_nonempty_unconditional_of_inf_dyn_zero s hC hB hinf⟩⟩

end
end MandelbrotArea.Periods
