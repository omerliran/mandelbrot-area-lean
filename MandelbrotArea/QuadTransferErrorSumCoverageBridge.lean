module

public import MandelbrotArea.QuadTransferTwinGeometryProbeBridge

/-!
# Pass 65: Exact `¬Return.Pass` Characterization, `Moving.Qualified` Null Locus, and Simultaneous Forward/Backward Dual Spike

This module combines Pass 64 (`QuadTransferTwinGeometryProbeBridge`) with prebuilt
`OriginCoverage`, `ReturnGrowth`, and `ErrorSum` (prebuilt `.olean` imports only):

1. **Exact characterization of `¬Return.Pass c i` & single-step `Return.increment` spike:**
   - `not_return_pass_iff_of_infiniteReturns`: on any `InfiniteReturns c`,
     `¬Return.Pass c i ↔ deriv (critical i) c = 0 ∨ 1 ≤ Return.errorSum c (Return.radius c i) (Return.width c i) i`.
   - `errorSum_spike_step`: `1 ≤ Return.errorSum c r t i` forces `0 < i` and a single step
     `k < i` with `1 ≤ (i : ℝ) * Return.increment c r t k`.
   - `not_return_pass_zero_deriv_or_increment_spike`: combines the two on `InfiniteReturns c`.
2. **Unconditional zero-area theorem for the `Moving.Qualified` coverage locus:**
   - `infiniteReturns_moving_qualified_locus_null`: for any `K > 0`,
     `volume {c | InfiniteReturns c ∧ ∃ᶠ n, ∃ R g, CentralInverse c n R g ∧ c ≠ g 0 ∧ Moving.Qualified c (g 0) n R ∧ phaseValue c n (g 0) ≤ K} = 0`.
   - `not_ample_eventually_no_moving_qualified`: on `¬Ample c`, eventual exclusion of
     `Moving.Qualified` branches with `phaseValue ≤ K`.
3. **Simultaneous forward + backward dual-spike obstruction on Half A + `¬Ample c`:**
   - `halfA_frequently_paired_dual_spike_of_not_ample`: at infinitely many arbitrarily deep
     `Paired` returns `i`, BOTH the forward `Return.increment` spike (or `deriv (critical i) c = 0`)
     AND the backward `OriginShift.part` spike (or `partialSum c (ψ 0) i = 0`) hold simultaneously.

Honest status: `infiniteReturns_moving_qualified_locus_null` is an unconditional zero-area theorem
for that sub-locus; unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity
open Rigidity.Backward Rigidity.Moving

/-- **Exact characterization of `¬Return.Pass c i` on any `InfiniteReturns c`:** -/
public theorem not_return_pass_iff_of_infiniteReturns {c : ℂ} {i : ℕ} (s : InfiniteReturns c) :
    ¬Return.Pass c i ↔
      deriv (critical i) c = 0 ∨
        1 ≤ Return.errorSum c (Return.radius c i) (Return.width c i) i := by
  have hcrit_pos : 0 < ‖critical i c‖ := norm_pos_iff.mpr (s.no_center i)
  have hdyn_ne : dyn c i ≠ 0 := s.nonzero i
  have hdyn_pos : 0 < ‖dyn c i‖ := norm_pos_iff.mpr hdyn_ne
  have htp : 0 < Return.width c i := by unfold Return.width; positivity
  constructor
  · intro hnp
    by_cases hder : deriv (critical i) c = 0
    · exact Or.inl hder
    · right
      have hrp : 0 < Return.radius c i := by
        unfold Return.radius
        have hd : 0 < ‖deriv (critical i) c‖ := norm_pos_iff.mpr hder
        positivity
      by_contra hlt
      exact hnp ⟨hrp, htp, hdyn_ne, not_le.mp hlt⟩
  · rintro (hder | hsum) hp
    · exact hp.regular hder
    · exact hsum.not_gt hp.bound

/-- **Single-step pigeonhole spike from `1 ≤ Return.errorSum c r t i`:** -/
public theorem errorSum_spike_step {c : ℂ} {r t : ℝ} {i : ℕ}
    (h : 1 ≤ Return.errorSum c r t i) :
    0 < i ∧ ∃ k < i, 1 ≤ (i : ℝ) * Return.increment c r t k := by
  have hi : 0 < i := by
    by_contra h0
    have hz : i = 0 := Nat.eq_zero_of_not_pos h0
    subst hz
    simp [Return.errorSum] at h
    norm_num at h
  refine ⟨hi, ?_⟩
  by_contra hno
  push Not at hno
  have hpos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hterm : ∀ k ∈ Finset.range i, Return.increment c r t k < 1 / (i : ℝ) := by
    intro k hk
    rw [lt_div_iff₀ hpos, mul_comm]
    exact hno k (Finset.mem_range.mp hk)
  have hne : (Finset.range i).Nonempty := Finset.nonempty_range_iff.mpr hi.ne'
  have hsum : Return.errorSum c r t i < ∑ _k ∈ Finset.range i, (1 / (i : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, mul_inv_cancel₀ hpos.ne'] at hsum
  linarith

/-- **Every failed `Return.Pass c i` on `InfiniteReturns c` gives either `deriv = 0` or a single-step `Return.increment` spike:** -/
public theorem not_return_pass_zero_deriv_or_increment_spike {c : ℂ} {i : ℕ}
    (s : InfiniteReturns c) (hnp : ¬Return.Pass c i) :
    deriv (critical i) c = 0 ∨
      0 < i ∧ ∃ k < i, 1 ≤ (i : ℝ) * Return.increment c (Return.radius c i) (Return.width c i) k := by
  rcases (not_return_pass_iff_of_infiniteReturns s).mp hnp with hder | hsum
  · exact Or.inl hder
  · exact Or.inr (errorSum_spike_step hsum)

/-- **Unconditional zero-area theorem for the `Moving.Qualified` coverage locus:** -/
public theorem infiniteReturns_moving_qualified_locus_null {K : ℝ} (hK : 0 < K) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        ∃ R g, CentralInverse c n R g ∧ c ≠ g 0 ∧ Moving.Qualified c (g 0) n R ∧
          phaseValue c n (g 0) ≤ K} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1, Moving.coverage hK hc.2⟩

/-- **On `¬Ample c`, eventual exclusion of `Moving.Qualified` branches with `phaseValue ≤ K`:** -/
public theorem not_ample_eventually_no_moving_qualified {c : ℂ} (hna : ¬Ample c)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ R g,
      CentralInverse c n R g → c ≠ g 0 → phaseValue c n (g 0) ≤ K →
        ¬Moving.Qualified c (g 0) n R := by
  have hnf := not_frequently.mp fun hf ↦ hna (Moving.coverage hK hf)
  filter_upwards [hnf] with n hn R g hci hne hph hq
  exact hn ⟨R, g, hci, hne, hq, hph⟩

/-- **Simultaneous forward (`Return.increment`) + backward (`OriginShift.part`) dual-spike obstruction on Half A + `¬Ample c`:** -/
public theorem halfA_frequently_paired_dual_spike_of_not_ample :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, ∀ η : ℝ, InfiniteReturns c → ¬Ample c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
        ∀ δ : ℝ, 0 < δ →
          ∃ᶠ i : ℕ in atTop,
            ‖critical i c‖ < δ ∧
            η ≤ ‖dyn c (i + 1)‖ ∧
            ‖dyn c (i + 1)‖ ≤ K ∧
            (deriv (critical i) c = 0 ∨
              0 < i ∧ ∃ k < i,
                1 ≤ (i : ℝ) * Return.increment c (Return.radius c i) (Return.width c i) k) ∧
            ∃ φ r ψ, Carve.Paired c i ε K φ ∧
              CentralInverse c i r ψ ∧ c ≠ ψ 0 ∧ quad c (φ 0) = ψ 0 ∧
              4 * phaseValue c i (ψ 0) ≤ Carve.cap ε K η ∧
              (partialSum c (ψ 0) i = 0 ∨
                0 < i ∧ ∃ j < i,
                  1 < 64 * (i : ℝ) * part c (ψ 0) i (32 * Carve.cap ε K η) j) := by
  obtain ⟨ε, K, hε, hK, hfreq⟩ := halfA_frequently_paired_geometry_and_spike_of_not_ample
  refine ⟨ε, K, hε, hK, fun c η s hna hη hlower δ hδ ↦ (hfreq c η s hna hη hlower δ hδ).mono ?_⟩
  rintro i ⟨hcrit, hlow, hup, φ, r, ψ, hp, hci, hne, hq, hph, _, hnp, hback⟩
  exact ⟨hcrit, hlow, hup, not_return_pass_zero_deriv_or_increment_spike s hnp,
    φ, r, ψ, hp, hci, hne, hq, hph, hback⟩

end
end MandelbrotArea.Periods
