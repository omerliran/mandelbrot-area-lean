module

public import MandelbrotArea.QuadTransferIncrementSplitBridge

/-!
# Pass 67: Exact Algebraic Unpacking of `OriginShift.part`, Elementary `Carve.stable` Criterion, and Unified Elementary Dual Obstruction

This module imports only prebuilt `QuadTransferIncrementSplitBridge` and mirrors Pass 66 on
the backward `OriginShift.part` spike:

1. **Exact two-term split of `OriginShift.part`:**
   - `part_spike_dichotomy`: `0 < i`, `partialSum c z i ≠ 0`, and
     `1 < 64 * (i : ℝ) * part c z i t j` force either the quadratic tail spike
     `‖stateAt c z j‖ * ‖partialSum c z i‖ ^ 2 < 64 * i * t * ‖c - z‖ * ‖derivative c z j‖ * ‖rest c z i j‖ ^ 2`
     or the linear tail spike
     `‖stateAt c z j‖ * ‖partialSum c z i‖ < 128 * i * ‖c - z‖ * ‖derivative c z j‖ * ‖rest c z i j‖`.
2. **Elementary `¬Carve.stable` tri-dichotomy & sufficient `Carve.stable` criterion:**
   - `not_stable_explicit_tri_dichotomy`: every `¬Carve.stable c i y B` satisfies
     `partialSum c (quad c y) i = 0` or one of the two elementary tail spikes (with `2048 = 64 * 32`).
   - `stable_of_elementary_tail_bounds`: contrapositive sufficient criterion for `Carve.stable c i y B`
     with `sumCost`, `part`, and `relative` eliminated.
3. **Unconditional zero-area locus & unified elementary forward + backward dual obstruction on Half A + `¬Ample c`:**
   - `infiniteReturns_elementary_stable_locus_null`: unconditional `volume = 0` via
     `TwinCoverage.stable_coverage + ample_null`.
   - `halfA_frequently_paired_explicit_backward_obstruction_of_not_ample`: explicit backward tail
     obstruction at infinitely many deep `Paired` returns on Half A + `¬Ample c`.
   - `halfA_frequently_paired_elementary_dual_obstruction_of_not_ample`: combines Pass 66's
     elementary forward obstruction and Pass 67's elementary backward obstruction simultaneously
     at the same arbitrarily deep `Paired` return `i`.

Honest status: `infiniteReturns_elementary_stable_locus_null` is an unconditional zero-area
theorem for that sub-locus; unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity
open Rigidity.Backward Rigidity.Moving

/-- **Exact two-branch dichotomy from a single-step `OriginShift.part` spike:** -/
public theorem part_spike_dichotomy {c z : ℂ} {i j : ℕ} {t : ℝ}
    (hi : 0 < i) (hps : partialSum c z i ≠ 0)
    (hspike : 1 < 64 * (i : ℝ) * part c z i t j) :
    ‖stateAt c z j‖ * ‖partialSum c z i‖ ^ 2 <
      64 * (i : ℝ) * t * ‖c - z‖ * ‖derivative c z j‖ * ‖rest c z i j‖ ^ 2 ∨
    ‖stateAt c z j‖ * ‖partialSum c z i‖ <
      128 * (i : ℝ) * ‖c - z‖ * ‖derivative c z j‖ * ‖rest c z i j‖ := by
  have hst_pos : 0 < ‖stateAt c z j‖ := by
    by_contra h0
    have hze : ‖stateAt c z j‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    unfold part at hspike
    rw [hze, mul_zero, div_zero, zero_mul, mul_zero] at hspike
    norm_num at hspike
  have hps_pos : 0 < ‖partialSum c z i‖ := norm_pos_iff.mpr hps
  unfold part Moving.relative at hspike
  rw [norm_div] at hspike
  have hexpand : 64 * (i : ℝ) *
      (‖c - z‖ * ‖derivative c z j‖ / (2 * ‖stateAt c z j‖) *
        (t * (‖rest c z i j‖ / ‖partialSum c z i‖) ^ 2 +
          2 * (‖rest c z i j‖ / ‖partialSum c z i‖))) =
      (32 * (i : ℝ) * t * ‖c - z‖ * ‖derivative c z j‖ * ‖rest c z i j‖ ^ 2) /
        (‖stateAt c z j‖ * ‖partialSum c z i‖ ^ 2) +
      (64 * (i : ℝ) * ‖c - z‖ * ‖derivative c z j‖ * ‖rest c z i j‖) /
        (‖stateAt c z j‖ * ‖partialSum c z i‖) := by
    field_simp [hst_pos.ne', hps_pos.ne']
    ring
  rw [hexpand] at hspike
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have ht1 : (32 * (i : ℝ) * t * ‖c - z‖ * ‖derivative c z j‖ * ‖rest c z i j‖ ^ 2) /
      (‖stateAt c z j‖ * ‖partialSum c z i‖ ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ht2 : (64 * (i : ℝ) * ‖c - z‖ * ‖derivative c z j‖ * ‖rest c z i j‖) /
      (‖stateAt c z j‖ * ‖partialSum c z i‖) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Elementary tri-dichotomy for any failed `Carve.stable c i y B`:** -/
public theorem not_stable_explicit_tri_dichotomy {c y : ℂ} {i : ℕ} {B : ℝ}
    (hns : ¬Carve.stable c i y B) :
    partialSum c (quad c y) i = 0 ∨
    (0 < i ∧ ∃ j < i,
      ‖stateAt c (quad c y) j‖ * ‖partialSum c (quad c y) i‖ ^ 2 <
        2048 * (i : ℝ) * B * ‖c - quad c y‖ * ‖derivative c (quad c y) j‖ *
          ‖rest c (quad c y) i j‖ ^ 2) ∨
    (0 < i ∧ ∃ j < i,
      ‖stateAt c (quad c y) j‖ * ‖partialSum c (quad c y) i‖ <
        128 * (i : ℝ) * ‖c - quad c y‖ * ‖derivative c (quad c y) j‖ *
          ‖rest c (quad c y) i j‖) := by
  by_cases hps : partialSum c (quad c y) i = 0
  · exact Or.inl hps
  · have hbig : 1 < 64 * sumCost c (quad c y) i (32 * B) := by
      by_contra hle
      exact hns ⟨hps, not_lt.mp hle⟩
    obtain ⟨hi, j, hj, hsp⟩ := sumCost_spike_step hbig
    rcases part_spike_dichotomy hi hps hsp with hq | hl
    · right; left
      refine ⟨hi, j, hj, ?_⟩
      linarith
    · right; right
      exact ⟨hi, j, hj, hl⟩

/-- **Elementary sufficient criterion for `Carve.stable c i y B` (eliminating `sumCost`, `part`, and `relative`):** -/
public theorem stable_of_elementary_tail_bounds {c y : ℂ} {i : ℕ} {B : ℝ}
    (hps : partialSum c (quad c y) i ≠ 0)
    (hquad : ∀ j < i,
      2048 * (i : ℝ) * B * ‖c - quad c y‖ * ‖derivative c (quad c y) j‖ *
        ‖rest c (quad c y) i j‖ ^ 2 ≤
      ‖stateAt c (quad c y) j‖ * ‖partialSum c (quad c y) i‖ ^ 2)
    (hlin : ∀ j < i,
      128 * (i : ℝ) * ‖c - quad c y‖ * ‖derivative c (quad c y) j‖ *
        ‖rest c (quad c y) i j‖ ≤
      ‖stateAt c (quad c y) j‖ * ‖partialSum c (quad c y) i‖) :
    Carve.stable c i y B := by
  by_contra hns
  rcases not_stable_explicit_tri_dichotomy hns with h0 | ⟨_, j, hj, hq⟩ | ⟨_, j, hj, hl⟩
  · exact hps h0
  · exact (hquad j hj).not_gt hq
  · exact (hlin j hj).not_gt hl

/-- **Unconditional zero-area theorem for the elementary `Paired ∧ tail-bounded` sub-locus:** -/
public theorem infiniteReturns_elementary_stable_locus_null {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ η : ℝ, 0 < η ∧
        ∃ᶠ i : ℕ in atTop, η ≤ ‖dyn c (i + 1)‖ ∧
          ∃ φ, Carve.Paired c i ε L φ ∧
            partialSum c (quad c (φ 0)) i ≠ 0 ∧
            (∀ j < i,
              2048 * (i : ℝ) * Carve.cap ε L η * ‖c - quad c (φ 0)‖ *
                ‖derivative c (quad c (φ 0)) j‖ * ‖rest c (quad c (φ 0)) i j‖ ^ 2 ≤
              ‖stateAt c (quad c (φ 0)) j‖ * ‖partialSum c (quad c (φ 0)) i‖ ^ 2) ∧
            (∀ j < i,
              128 * (i : ℝ) * ‖c - quad c (φ 0)‖ * ‖derivative c (quad c (φ 0)) j‖ *
                ‖rest c (quad c (φ 0)) i j‖ ≤
              ‖stateAt c (quad c (φ 0)) j‖ * ‖partialSum c (quad c (φ 0)) i‖)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) (infiniteReturns_paired_stable_locus_null hε hL)
  obtain ⟨s, η, hη, hfreq⟩ := hc
  refine ⟨s, η, hη, hfreq.mono ?_⟩
  rintro i ⟨hlow, φ, hp, hps, hq, hl⟩
  exact ⟨hlow, φ, hp, stable_of_elementary_tail_bounds hps hq hl⟩

/-- **Explicit Half A + `¬Ample c` backward tail obstruction at infinitely many deep `Paired` returns:** -/
public theorem halfA_frequently_paired_explicit_backward_obstruction_of_not_ample :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, ∀ η : ℝ, InfiniteReturns c → ¬Ample c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
        ∀ δ : ℝ, 0 < δ →
          ∃ᶠ i : ℕ in atTop,
            ‖critical i c‖ < δ ∧
            η ≤ ‖dyn c (i + 1)‖ ∧
            ‖dyn c (i + 1)‖ ≤ K ∧
            ∃ φ, Carve.Paired c i ε K φ ∧
              (partialSum c (quad c (φ 0)) i = 0 ∨
                (0 < i ∧ ∃ j < i,
                  ‖stateAt c (quad c (φ 0)) j‖ * ‖partialSum c (quad c (φ 0)) i‖ ^ 2 <
                    2048 * (i : ℝ) * Carve.cap ε K η * ‖c - quad c (φ 0)‖ *
                      ‖derivative c (quad c (φ 0)) j‖ * ‖rest c (quad c (φ 0)) i j‖ ^ 2) ∨
                (0 < i ∧ ∃ j < i,
                  ‖stateAt c (quad c (φ 0)) j‖ * ‖partialSum c (quad c (φ 0)) i‖ <
                    128 * (i : ℝ) * ‖c - quad c (φ 0)‖ * ‖derivative c (quad c (φ 0)) j‖ *
                      ‖rest c (quad c (φ 0)) i j‖)) := by
  obtain ⟨ε, K, hε, hK, hfreq⟩ := halfA_frequently_paired_not_stable_of_not_ample
  refine ⟨ε, K, hε, hK, fun c η s hna hη hlower δ hδ ↦ (hfreq c η s hna hη hlower δ hδ).mono ?_⟩
  rintro i ⟨hcrit, hlow, hup, φ, hp, _, hdisj⟩
  have hns : ¬Carve.stable c i (φ 0) (Carve.cap ε K η) := by
    intro hs
    rcases hdisj with h0 | hbig
    · exact hs.1 h0
    · exact hbig.not_ge hs.2
  exact ⟨hcrit, hlow, hup, φ, hp, not_stable_explicit_tri_dichotomy hns⟩

/-- **Unified elementary forward + backward dual obstruction on Half A + `¬Ample c`:**
At infinitely many arbitrarily deep `Paired` returns `i`, BOTH Pass 66's elementary forward
obstruction AND Pass 67's elementary backward tail obstruction hold simultaneously. -/
public theorem halfA_frequently_paired_elementary_dual_obstruction_of_not_ample :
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
                  8 * (i : ℝ) * K * ‖deriv (critical k) c‖ ^ 2)) ∧
            ∃ φ, Carve.Paired c i ε K φ ∧
              (partialSum c (quad c (φ 0)) i = 0 ∨
                (0 < i ∧ ∃ j < i,
                  ‖stateAt c (quad c (φ 0)) j‖ * ‖partialSum c (quad c (φ 0)) i‖ ^ 2 <
                    2048 * (i : ℝ) * Carve.cap ε K η * ‖c - quad c (φ 0)‖ *
                      ‖derivative c (quad c (φ 0)) j‖ * ‖rest c (quad c (φ 0)) i j‖ ^ 2) ∨
                (0 < i ∧ ∃ j < i,
                  ‖stateAt c (quad c (φ 0)) j‖ * ‖partialSum c (quad c (φ 0)) i‖ <
                    128 * (i : ℝ) * ‖c - quad c (φ 0)‖ * ‖derivative c (quad c (φ 0)) j‖ *
                      ‖rest c (quad c (φ 0)) i j‖)) := by
  obtain ⟨ε, K, hε, hK, hfreq⟩ := halfA_frequently_paired_not_stable_of_not_ample
  refine ⟨ε, K, hε, hK, fun c η s hna hη hlower δ hδ ↦ (hfreq c η s hna hη hlower δ hδ).mono ?_⟩
  rintro i ⟨hcrit, hlow, hup, φ, hp, hnp, hdisj⟩
  have hfwd : deriv (critical i) c = 0 ∨
      (0 < i ∧ ∃ k < i, η * ‖critical k c‖ ≤ 4 * (i : ℝ) * ‖critical i c‖ ^ 2 * ‖dyn c k‖) ∨
      (0 < i ∧ ∃ k < i, η * ‖deriv (critical i) c‖ ^ 2 ≤
        8 * (i : ℝ) * K * ‖deriv (critical k) c‖ ^ 2) := by
    rcases not_return_pass_explicit_tri_dichotomy s hnp with h0 | ⟨hi, k, hk, hd⟩ | ⟨hi, k, hk, hp'⟩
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
  have hns : ¬Carve.stable c i (φ 0) (Carve.cap ε K η) := by
    intro hs
    rcases hdisj with h0 | hbig
    · exact hs.1 h0
    · exact hbig.not_ge hs.2
  exact ⟨hcrit, hlow, hup, hfwd, φ, hp, not_stable_explicit_tri_dichotomy hns⟩

end
end MandelbrotArea.Periods
