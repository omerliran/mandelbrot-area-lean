module

public import MandelbrotArea.QuadTransferRimMixedReturnBridge
public import MandelbrotArea.TwinCoverage

/-!
# Pass 63: `TwinReturns` / `TwinCoverage` Pinch, Zero-Area `stable` Locus, and Half-A / `hidden` Obstructions

This module combines Pass 62 (`QuadTransferRimMixedReturnBridge`) with prebuilt `TwinReturns`
and `TwinCoverage` (prebuilt `.olean` imports only):

1. **Unconditional `Paired` two-sided pinch & polynomial `twinSize` cap on every `InfiniteReturns c`:**
   - `paired_pinch_and_twinSize_cap`: any `Carve.Paired c i ε K φ` on `InfiniteReturns c`
     satisfies `1 / (i + 2)^3 ≤ ‖dyn c (i + 1)‖ ≤ K` and
     `Carve.twinSize c i (φ 0) ^ ε ≤ K * (i + 2)^3`.
   - `infiniteReturns_frequently_paired_pinch`: universal `ε, K > 0` yielding infinitely many
     arbitrarily deep `Paired` returns with the two-sided pinch, `(quad c)^[i + 1] (φ 0) = 0`,
     `‖critical i c‖ ≤ 64 * ‖φ 0‖ * ‖mulAt c (φ 0) (i + 1)‖`, and `twinSize ^ ε ≤ K * (i + 2)^3`.
2. **Unconditional zero-area locus via `TwinCoverage.stable_coverage` + `ample_null`:**
   - `infiniteReturns_paired_stable_locus_null`: for any `ε > 0, L > 0`, the set of
     `InfiniteReturns` parameters admitting some `η > 0` with infinitely many `i` satisfying
     `η ≤ ‖dyn c (i + 1)‖ ∧ ∃ φ, Paired c i ε L φ ∧ stable c i (φ 0) (cap ε L η)` has
     `volume = 0`.
3. **Forced non-stability & `¬Return.Pass` on `¬Ample c` (Half A and Half A + `hidden`):**
   - `infiniteReturns_frequently_paired_not_pass_of_not_ample`: on `InfiniteReturns c ∧ ¬Ample c`,
     infinitely many arbitrarily deep `Paired` returns satisfy `¬Return.Pass c i`, and for every
     `η > 0` eventually either `‖dyn c (i + 1)‖ < η` or `¬stable c i (φ 0) (cap ε K η)`.
   - `halfA_frequently_paired_not_stable_of_not_ample`: on Half A (`∀ m, η ≤ ‖dyn c m‖`) with
     `¬Ample c`, infinitely many arbitrarily deep `Paired` returns simultaneously satisfy
     `η ≤ ‖dyn c (i + 1)‖ ≤ K`, `¬Return.Pass c i`, and
     `partialSum c (quad c (φ 0)) i = 0 ∨ 1 < 64 * sumCost c (quad c (φ 0)) i (32 * cap ε K η)`.
   - `halfA_hidden_frequently_paired_not_stable_and_linear_cancel_of_not_ample`: on Half A +
     `c ∈ hidden` (`ball c R ⊆ hidden`) + `¬Ample c`, infinitely many arbitrarily deep `Paired`
     returns combine the forced `partialSum = 0 ∨ 1 < 64 * sumCost` obstruction with
     `‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ≤ (8 / (R * η)) * ‖critical i c‖`.

Honest status: `infiniteReturns_paired_stable_locus_null` is an unconditional zero-area theorem
for the `Paired ∧ stable` sub-locus; unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity
open Rigidity.Backward Rigidity.Moving

/-- **Two-sided `‖dyn c (i + 1)‖` pinch & polynomial `twinSize` cap at any `Carve.Paired` return:** -/
public theorem paired_pinch_and_twinSize_cap {c : ℂ} {i : ℕ} {ε K : ℝ} {φ : ℂ → ℂ}
    (s : InfiniteReturns c) (hε : 0 < ε) (hp : Carve.Paired c i ε K φ) :
    1 / ((i : ℝ) + 2) ^ (3 : ℕ) ≤ ‖dyn c (i + 1)‖ ∧
    ‖dyn c (i + 1)‖ ≤ K ∧
    Carve.twinSize c i (φ 0) ^ ε ≤ K * ((i : ℝ) + 2) ^ (3 : ℕ) := by
  have hdyn_ne : dyn c (i + 1) ≠ 0 := s.nonzero (i + 1)
  have hdyn_pos : 0 < ‖dyn c (i + 1)‖ := norm_pos_iff.mpr hdyn_ne
  have hopt : ‖(dyn c (i + 1))⁻¹‖ ≤ (((i + 1 : ℕ) : ℝ) + 1) ^ Optimal.exponent :=
    Optimal.returns s (i + 1)
  have hcast : (((i + 1 : ℕ) : ℝ) + 1) = (i : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hopt
  have hbase : (1 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hrpow : ((i : ℝ) + 2) ^ Optimal.exponent ≤ ((i : ℝ) + 2) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase Optimal.exponent_lt.le
  have h3 : ((i : ℝ) + 2) ^ (3 : ℝ) = ((i : ℝ) + 2) ^ (3 : ℕ) := Real.rpow_natCast _ 3
  have hinv_le : ‖(dyn c (i + 1))⁻¹‖ ≤ ((i : ℝ) + 2) ^ (3 : ℕ) := hopt.trans (hrpow.trans_eq h3)
  have hpow_pos : (0 : ℝ) < ((i : ℝ) + 2) ^ (3 : ℕ) := by positivity
  have hlow : 1 / ((i : ℝ) + 2) ^ (3 : ℕ) ≤ ‖dyn c (i + 1)‖ := by
    rw [div_le_iff₀ hpow_pos]
    have hinv_eq : ‖(dyn c (i + 1))⁻¹‖ = ‖dyn c (i + 1)‖⁻¹ := norm_inv _
    rw [hinv_eq] at hinv_le
    have hmul := mul_le_mul_of_nonneg_left hinv_le hdyn_pos.le
    rwa [mul_inv_cancel₀ hdyn_pos.ne'] at hmul
  have hup : ‖dyn c (i + 1)‖ ≤ K := hp.forward hε
  have hK_nonneg : 0 ≤ K := le_trans (norm_nonneg _) hup
  have htwin : Carve.twinSize c i (φ 0) ^ ε ≤ K * ((i : ℝ) + 2) ^ (3 : ℕ) := by
    have h1 : Carve.twinSize c i (φ 0) ^ ε ≤ K / ‖dyn c (i + 1)‖ := by
      rw [le_div_iff₀ hdyn_pos, mul_comm]
      exact hp.bound
    have hinv_eq : ‖(dyn c (i + 1))⁻¹‖ = ‖dyn c (i + 1)‖⁻¹ := norm_inv _
    rw [hinv_eq] at hinv_le
    calc Carve.twinSize c i (φ 0) ^ ε
        ≤ K * ‖dyn c (i + 1)‖⁻¹ := by rwa [div_eq_mul_inv] at h1
      _ ≤ K * ((i : ℝ) + 2) ^ (3 : ℕ) := mul_le_mul_of_nonneg_left hinv_le hK_nonneg
  exact ⟨hlow, hup, htwin⟩

/-- **Universal-constant frequent `Paired` returns with two-sided pinch, preimage return, and `twinSize` cap:** -/
public theorem infiniteReturns_frequently_paired_pinch :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
        ∃ᶠ i : ℕ in atTop,
          ‖critical i c‖ < δ ∧
          1 / ((i : ℝ) + 2) ^ (3 : ℕ) ≤ ‖dyn c (i + 1)‖ ∧
          ‖dyn c (i + 1)‖ ≤ K ∧
          ∃ φ, Carve.Paired c i ε K φ ∧
            (quad c)^[i + 1] (φ 0) = 0 ∧
            ‖critical i c‖ ≤ 64 * ‖φ 0‖ * ‖mulAt c (φ 0) (i + 1)‖ ∧
            Carve.twinSize c i (φ 0) ^ ε ≤ K * ((i : ℝ) + 2) ^ (3 : ℕ) := by
  obtain ⟨ε, K, hε, hK, htw⟩ := Carve.twin_returns
  refine ⟨ε, K, hε, hK, fun c s δ hδ ↦ (htw c s δ hδ).mono ?_⟩
  rintro i ⟨hcrit, φ, hp⟩
  obtain ⟨hlow, hup, htwin⟩ := paired_pinch_and_twinSize_cap s hε hp
  exact ⟨hcrit, hlow, hup, φ, hp, hp.returns, hp.lower, htwin⟩

/-- **Unconditional zero-area theorem for the lower-bounded `Paired ∧ stable` locus:** -/
public theorem infiniteReturns_paired_stable_locus_null {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ η : ℝ, 0 < η ∧
        ∃ᶠ i : ℕ in atTop, η ≤ ‖dyn c (i + 1)‖ ∧
          ∃ φ, Carve.Paired c i ε L φ ∧ Carve.stable c i (φ 0) (Carve.cap ε L η)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  obtain ⟨s, η, hη, hfreq⟩ := hc
  exact ⟨s.exceptional_mem.1, Carve.stable_coverage hε hL hη hfreq⟩

/-- **Unconditional `¬Ample c` obstruction along `Paired` returns:** -/
public theorem infiniteReturns_frequently_paired_not_pass_of_not_ample :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, InfiniteReturns c → ¬Ample c → ∀ η δ : ℝ, 0 < η → 0 < δ →
        ∃ᶠ i : ℕ in atTop,
          ‖critical i c‖ < δ ∧
          ‖dyn c (i + 1)‖ ≤ K ∧
          ∃ φ, Carve.Paired c i ε K φ ∧
            ¬Return.Pass c i ∧
            (Carve.stable c i (φ 0) (Carve.cap ε K η) → ‖dyn c (i + 1)‖ < η) := by
  obtain ⟨ε, K, hε, hK, htw⟩ := Carve.twin_returns
  refine ⟨ε, K, hε, hK, fun c s hna η δ hη hδ ↦ ?_⟩
  have hnc := Carve.no_coverage hna hε hK hη
  refine ((htw c s δ hδ).and_eventually hnc).mono ?_
  rintro i ⟨⟨hcrit, φ, hp⟩, hfor⟩
  obtain ⟨hnp, hst⟩ := hfor φ hp
  exact ⟨hcrit, hp.forward hε, φ, hp, hnp, hst⟩

/-- **Half A + `¬Ample c` forces `partialSum = 0 ∨ 1 < 64 * sumCost` at infinitely many deep `Paired` returns:** -/
public theorem halfA_frequently_paired_not_stable_of_not_ample :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, ∀ η : ℝ, InfiniteReturns c → ¬Ample c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
        ∀ δ : ℝ, 0 < δ →
          ∃ᶠ i : ℕ in atTop,
            ‖critical i c‖ < δ ∧
            η ≤ ‖dyn c (i + 1)‖ ∧
            ‖dyn c (i + 1)‖ ≤ K ∧
            ∃ φ, Carve.Paired c i ε K φ ∧
              ¬Return.Pass c i ∧
              (partialSum c (quad c (φ 0)) i = 0 ∨
                1 < 64 * sumCost c (quad c (φ 0)) i (32 * Carve.cap ε K η)) := by
  obtain ⟨ε, K, hε, hK, hfreq⟩ := infiniteReturns_frequently_paired_not_pass_of_not_ample
  refine ⟨ε, K, hε, hK, fun c η s hna hη hlower δ hδ ↦ (hfreq c s hna η δ hη hδ).mono ?_⟩
  rintro i ⟨hcrit, hup, φ, hp, hnp, hst⟩
  have hlow : η ≤ ‖dyn c (i + 1)‖ := hlower (i + 1)
  have hns : ¬Carve.stable c i (φ 0) (Carve.cap ε K η) := fun hs ↦ (hst hs).not_ge hlow
  have hdisj : partialSum c (quad c (φ 0)) i = 0 ∨
      1 < 64 * sumCost c (quad c (φ 0)) i (32 * Carve.cap ε K η) := by
    by_contra h
    push Not at h
    exact hns ⟨h.1, h.2⟩
  exact ⟨hcrit, hlow, hup, φ, hp, hnp, hdisj⟩

/-- **Combined Half A + `hidden` + `¬Ample c` obstruction:**
At infinitely many arbitrarily deep `Paired` returns `i`, simultaneously:
`η ≤ ‖dyn c (i + 1)‖ ≤ K`, `‖∑_{j ≤ i} (dyn c j)⁻¹‖ ≤ (8 / (R * η)) * ‖critical i c‖`,
`¬Return.Pass c i`, and `partialSum = 0 ∨ 1 < 64 * sumCost`. -/
public theorem halfA_hidden_frequently_paired_not_stable_and_linear_cancel_of_not_ample :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, ∀ η R : ℝ, InfiniteReturns c → ¬Ample c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
        0 < R → ball c R ⊆ hidden → ∀ δ : ℝ, 0 < δ →
          ∃ᶠ i : ℕ in atTop,
            ‖critical i c‖ < δ ∧
            η ≤ ‖dyn c (i + 1)‖ ∧
            ‖dyn c (i + 1)‖ ≤ K ∧
            ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ≤ (8 / (R * η)) * ‖critical i c‖ ∧
            ∃ φ, Carve.Paired c i ε K φ ∧
              ¬Return.Pass c i ∧
              (partialSum c (quad c (φ 0)) i = 0 ∨
                1 < 64 * sumCost c (quad c (φ 0)) i (32 * Carve.cap ε K η)) := by
  obtain ⟨ε, K, hε, hK, hfreq⟩ := halfA_frequently_paired_not_stable_of_not_ample
  refine ⟨ε, K, hε, hK, fun c η R s hna hη hlower hR hball δ hδ ↦ ?_⟩
  have hsubM : ball c R ⊆ M := hball.trans (fun _ hx ↦ interior_subset hx.1)
  refine (hfreq c η s hna hη hlower δ hδ).mono ?_
  rintro i ⟨hcrit, hlow, hup, φ, hp, hnp, hdisj⟩
  have hd_ne : dyn c i ≠ 0 := s.nonzero i
  have hd_pos : 0 < ‖dyn c i‖ := norm_pos_iff.mpr hd_ne
  have hdyn_succ_eq : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
    rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
  have hcrit_pos : 0 < ‖critical i c‖ := by
    by_contra h0
    have hze : ‖critical i c‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [hze, mul_zero, zero_mul] at hdyn_succ_eq
    linarith
  have hdyn_i : η / (2 * ‖critical i c‖) ≤ ‖dyn c i‖ := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    linarith
  have hratio : ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ =
      ‖deriv (critical i) c‖ / ‖dyn c i‖ := by
    rw [← norm_div, ratio_up_to hd_ne]
  have hcap : ‖deriv (critical i) c‖ ≤ 4 / R := CenterCount.interior_cap hsubM hR i
  have hcancel : ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ≤ (8 / (R * η)) * ‖critical i c‖ := by
    rw [hratio, div_le_iff₀ hd_pos]
    have h1 := mul_le_mul_of_nonneg_left hdyn_i
      (by positivity : (0 : ℝ) ≤ (8 / (R * η)) * ‖critical i c‖)
    have heq : (8 / (R * η)) * ‖critical i c‖ * (η / (2 * ‖critical i c‖)) = 4 / R := by
      field_simp [hR.ne', hη.ne', hcrit_pos.ne']
      ring
    linarith
  exact ⟨hcrit, hlow, hup, hcancel, φ, hp, hnp, hdisj⟩

end
end MandelbrotArea.Periods
