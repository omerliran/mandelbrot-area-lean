module

public import MandelbrotArea.QuadTransferTwinCoverageObstructionBridge

/-!
# Pass 64: `SingleReturn` Probe/Newton Null Loci, `TwinGeometry` Controls, and Single-Step `sumCost` Spike

This module combines Pass 63 (`QuadTransferTwinCoverageObstructionBridge`) with prebuilt
`SingleReturn`, `TwinGeometry`, `OriginShift`, and `InverseSums` (prebuilt `.olean` imports only):

1. **Unconditional zero-area sub-loci via `SingleReturn.from_probes` / `from_newton` + `ample_null`:**
   - `infiniteReturns_return_probes_null`: for any `K > 0`,
     `volume {c | InfiniteReturns c ∧ ∃ᶠ n, ∃ a, Return.Pass a n ∧ Return.size c a n ≤ K} = 0`.
   - `infiniteReturns_return_newton_null`: for any `K > 0`,
     `volume {c | InfiniteReturns c ∧ ∃ᶠ n, Return.Pass (Return.newton n c) n ∧ Return.size c (Return.newton n c) n ≤ K} = 0`.
   - `not_ample_eventually_no_return_probes_or_newton`: on `¬Ample c`, for every `K > 0`,
     eventually `∀ a, Return.Pass a n → K < Return.size c a n` and
     `Return.Pass (Return.newton n c) n → K < Return.size c (Return.newton n c) n`.
2. **Full `TwinGeometry` controls & single-index `sumCost` pigeonhole spike:**
   - `paired_full_geometry`: combines `TwinGeometry.size_parts` and `Paired.controls` at any
     `Paired c i ε K φ` with `twinSize c i (φ 0) ≤ B`.
   - `sumCost_spike_step`: `1 < 64 * sumCost c z i t` forces `0 < i` and a single step
     `j < i` with `1 < 64 * (i : ℝ) * part c z i t j`.
   - `halfA_frequently_paired_geometry_and_spike_of_not_ample`: on Half A (`∀ m, η ≤ ‖dyn c m‖`)
     with `¬Ample c`, infinitely many arbitrarily deep `Paired` returns simultaneously satisfy
     all `TwinGeometry` controls (with `B = cap ε K η`), `¬Return.Pass c i`, and either
     `partialSum c (ψ 0) i = 0` or `0 < i ∧ ∃ j < i, 1 < 64 * (i : ℝ) * part c (ψ 0) i (32 * B) j`.

Honest status: `infiniteReturns_return_probes_null` and `infiniteReturns_return_newton_null` are
unconditional zero-area theorems for those sub-loci; unconditional
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity
open Rigidity.Backward Rigidity.Moving

/-- **Unconditional zero-area theorem for the `Return.Pass` probe sub-locus:** -/
public theorem infiniteReturns_return_probes_null {K : ℝ} (hK : 0 < K) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ∃ a : ℂ, Return.Pass a n ∧ Return.size c a n ≤ K} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1, Return.from_probes hK hc.2⟩

/-- **Unconditional zero-area theorem for the `Return.Pass` Newton sub-locus:** -/
public theorem infiniteReturns_return_newton_null {K : ℝ} (hK : 0 < K) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        Return.Pass (Return.newton n c) n ∧ Return.size c (Return.newton n c) n ≤ K} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1, Return.from_newton hK hc.2⟩

/-- **On `¬Ample c`, every `Return.Pass` probe and Newton probe eventually has `K < size c a n`:** -/
public theorem not_ample_eventually_no_return_probes_or_newton {c : ℂ} (hna : ¬Ample c)
    {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      (∀ a : ℂ, Return.Pass a n → K < Return.size c a n) ∧
      (Return.Pass (Return.newton n c) n → K < Return.size c (Return.newton n c) n) := by
  have hp : ∀ᶠ n : ℕ in atTop, ¬∃ a : ℂ, Return.Pass a n ∧ Return.size c a n ≤ K :=
    not_frequently.mp fun hf ↦ hna (Return.from_probes hK hf)
  have hn : ∀ᶠ n : ℕ in atTop,
      ¬(Return.Pass (Return.newton n c) n ∧ Return.size c (Return.newton n c) n ≤ K) :=
    not_frequently.mp fun hf ↦ hna (Return.from_newton hK hf)
  filter_upwards [hp, hn] with n hnp hnn
  refine ⟨fun a hpa ↦ ?_, fun hpn ↦ ?_⟩
  · by_contra hle
    exact hnp ⟨a, hpa, not_lt.mp hle⟩
  · by_contra hle
    exact hnn ⟨hpn, not_lt.mp hle⟩

/-- **Full `TwinGeometry` controls at any `Carve.Paired` return with `twinSize ≤ B`:** -/
public theorem paired_full_geometry {c : ℂ} {i : ℕ} {ε K B : ℝ} {φ : ℂ → ℂ}
    (s : InfiniteReturns c) (hp : Carve.Paired c i ε K φ) (hb : Carve.twinSize c i (φ 0) ≤ B) :
    1 ≤ B ∧
    ‖mulAt c (φ 0) (i + 1)‖ ^ 2 ≤ B ∧
    ‖φ 0‖ ^ 2 ≤ B * ‖critical i c‖ ^ 2 ∧
    2 * ‖φ 0‖ * ‖mulAt c (φ 0) (i + 1)‖ ≤ B * ‖critical i c‖ ∧
    ∃ r ψ, CentralInverse c i r ψ ∧ c ≠ ψ 0 ∧ quad c (φ 0) = ψ 0 ∧
      4 * phaseValue c i (ψ 0) ≤ B ∧
      8 * ‖c - ψ 0‖ * ‖derivative c (ψ 0) i‖ ≤ 32 * B * r := by
  have hcrit_pos : 0 < ‖critical i c‖ := norm_pos_iff.mpr (s.no_center i)
  obtain ⟨h1, hmul, hφ, hprod⟩ := Carve.size_parts hcrit_pos hb
  exact ⟨h1, hmul, hφ, hprod, hp.controls hb⟩

/-- **Single-step pigeonhole spike from `1 < 64 * sumCost c z i t`:** -/
public theorem sumCost_spike_step {c z : ℂ} {i : ℕ} {t : ℝ}
    (h : 1 < 64 * sumCost c z i t) :
    0 < i ∧ ∃ j < i, 1 < 64 * (i : ℝ) * part c z i t j := by
  have hi : 0 < i := by
    by_contra h0
    have hz : i = 0 := Nat.eq_zero_of_not_pos h0
    subst hz
    simp [sumCost] at h
    norm_num at h
  refine ⟨hi, ?_⟩
  by_contra hno
  push Not at hno
  have hpos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hterm : ∀ j ∈ Finset.range i, part c z i t j ≤ 1 / (64 * (i : ℝ)) := by
    intro j hj
    rw [le_div_iff₀ (by positivity)]
    have hle := hno j (Finset.mem_range.mp hj)
    linarith
  have hsum : sumCost c z i t ≤ ∑ _j ∈ Finset.range i, (1 / (64 * (i : ℝ))) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsimp : (i : ℝ) * (1 / (64 * (i : ℝ))) = 1 / 64 := by
    field_simp [hpos.ne']
  rw [hsimp] at hsum
  linarith

/-- **Unified Half A + `¬Ample c` `TwinGeometry` controls + single-step `sumCost` spike obstruction:** -/
public theorem halfA_frequently_paired_geometry_and_spike_of_not_ample :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, ∀ η : ℝ, InfiniteReturns c → ¬Ample c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
        ∀ δ : ℝ, 0 < δ →
          ∃ᶠ i : ℕ in atTop,
            ‖critical i c‖ < δ ∧
            η ≤ ‖dyn c (i + 1)‖ ∧
            ‖dyn c (i + 1)‖ ≤ K ∧
            ∃ φ r ψ, Carve.Paired c i ε K φ ∧
              CentralInverse c i r ψ ∧ c ≠ ψ 0 ∧ quad c (φ 0) = ψ 0 ∧
              4 * phaseValue c i (ψ 0) ≤ Carve.cap ε K η ∧
              8 * ‖c - ψ 0‖ * ‖derivative c (ψ 0) i‖ ≤ 32 * Carve.cap ε K η * r ∧
              ¬Return.Pass c i ∧
              (partialSum c (ψ 0) i = 0 ∨
                0 < i ∧ ∃ j < i,
                  1 < 64 * (i : ℝ) * part c (ψ 0) i (32 * Carve.cap ε K η) j) := by
  obtain ⟨ε, K, hε, hK, hfreq⟩ := halfA_frequently_paired_not_stable_of_not_ample
  refine ⟨ε, K, hε, hK, fun c η s hna hη hlower δ hδ ↦ (hfreq c η s hna hη hlower δ hδ).mono ?_⟩
  rintro i ⟨hcrit, hlow, hup, φ, hp, hnp, hdisj⟩
  have hB : Carve.twinSize c i (φ 0) ≤ Carve.cap ε K η := hp.growth hε hη hlow
  obtain ⟨r, ψ, hci, hne, hq, hph, hder⟩ := hp.controls hB
  rw [hq] at hdisj
  refine ⟨hcrit, hlow, hup, φ, r, ψ, hp, hci, hne, hq, hph, hder, hnp, ?_⟩
  rcases hdisj with hzero | hbig
  · exact Or.inl hzero
  · exact Or.inr (sumCost_spike_step hbig)

end
end MandelbrotArea.Periods
