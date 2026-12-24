module

public import MandelbrotArea.QuadTransferSlowRateProfileBridge
public import MandelbrotArea.RimSaving

/-!
# Pass 62: Unconditional `Joint` / `Buffered` Return Pinch, Phase Caps, and Quantitative `hidden` Cancellation

This module combines Pass 61 (`QuadTransferSlowRateProfileBridge`) with prebuilt `RimSaving`
and `MixedReturn` (prebuilt `.olean` imports only):

1. **Unconditional universal-constant `Joint` return bounds on every `InfiniteReturns c`:**
   - `joint_dyn_succ_le`: any `Carve.Joint c i ε K r ψ` (with `0 < ε`) satisfies
     `‖dyn c (i + 1)‖ ≤ K`.
   - `joint_phase_poly_cap`: combining `Joint.mixed` with `Optimal.returns`,
     `(1 + phaseValue c i (ψ 0)) ^ ε ≤ K * ((i : ℝ) + 2) ^ 3` and
     `1 / ((i : ℝ) + 2) ^ 3 ≤ ‖dyn c (i + 1)‖ ≤ K`.
   - `infiniteReturns_frequently_joint_dyn_and_phase`: universal constants `ε > 0, K > 0` such
     that for EVERY `InfiniteReturns c` and every `δ > 0`, there are infinitely many `i` with
     `‖critical i c‖ < δ`, `‖dyn c (i + 1)‖ ≤ K`, and `(1 + phaseValue c i (ψ 0)) ^ ε ≤ K * (i + 2)^3`.
   - `infiniteReturns_frequently_buffered_margin`: universal constants `τ, σ, α, C` such that
     for EVERY `InfiniteReturns c` and every `δ > 0`, there are infinitely many `i` with
     `‖critical i c‖ < δ` and `Buffered c i f g v R τ σ α C w` obeying
     `w ^ 2 ≤ 4 * Carve.limit C * (1 - ‖v‖) ^ 2`.
2. **Half A & `hidden` quantitative consequences:**
   - `infiniteReturns_halfA_frequently_joint_uniform_phase`: on Half A (`∀ m, η ≤ ‖dyn c m‖`),
     at infinitely many arbitrarily deep `Joint` returns `i`, simultaneously
     `η ≤ ‖dyn c (i + 1)‖ ≤ K`, `η / (2 * ‖critical i c‖) ≤ ‖dyn c i‖`, and
     `(1 + phaseValue c i (ψ 0)) ^ ε ≤ K / η`.
   - `infiniteReturns_halfA_hidden_frequently_sum_inv_dyn_linear_in_critical`: on Half A with
     `c ∈ hidden` (`ball c R ⊆ hidden`), at infinitely many arbitrarily deep returns `i`,
     `‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ≤ (8 / (R * η)) * ‖critical i c‖`.
3. **A.e. simultaneous `Joint` + `SlowRate` returns:**
   - `infiniteReturns_ae_frequently_joint_and_slowRate`: for almost every `InfiniteReturns c`,
     every `δ > 0`, and every `ε' > 0`, there are infinitely many `i` with `‖critical i c‖ < δ`,
     `‖dyn c (i + 1)‖ ≤ K`, and `‖deriv (critical i) c‖ ≤ Real.exp (ε' * (i : ℝ) ^ ((2 : ℝ) / 3))`.

All 7 theorems are strictly unconditional structural results. Unconditional
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity

private lemma one_le_one_add_phaseValue_rpow {c : ℂ} {i : ℕ} {x : ℂ} {ε : ℝ} (hε : 0 < ε) :
    (1 : ℝ) ≤ (1 + phaseValue c i x) ^ ε := by
  have hp : 0 ≤ phaseValue c i x := by unfold phaseValue; positivity
  exact Real.one_le_rpow (by linarith) hε.le

/-- **Any `Carve.Joint c i ε K r ψ` (with `0 < ε`) caps `‖dyn c (i + 1)‖ ≤ K`:** -/
public theorem joint_dyn_succ_le {c : ℂ} {i : ℕ} {ε K r : ℝ} {ψ : ℂ → ℂ}
    (hε : 0 < ε) (hj : Carve.Joint c i ε K r ψ) :
    ‖dyn c (i + 1)‖ ≤ K := by
  have h1 := one_le_one_add_phaseValue_rpow (c := c) (i := i) (x := ψ 0) hε
  calc ‖dyn c (i + 1)‖
      = ‖dyn c (i + 1)‖ * 1 := (mul_one _).symm
    _ ≤ ‖dyn c (i + 1)‖ * (1 + phaseValue c i (ψ 0)) ^ ε :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ K := hj.mixed

/-- **Two-sided `‖dyn c (i + 1)‖` pinch & polynomial phase cap at any `Carve.Joint` return:** -/
public theorem joint_phase_poly_cap {c : ℂ} {i : ℕ} {ε K r : ℝ} {ψ : ℂ → ℂ}
    (s : InfiniteReturns c) (hε : 0 < ε) (hj : Carve.Joint c i ε K r ψ) :
    1 / ((i : ℝ) + 2) ^ (3 : ℕ) ≤ ‖dyn c (i + 1)‖ ∧
    ‖dyn c (i + 1)‖ ≤ K ∧
    (1 + phaseValue c i (ψ 0)) ^ ε ≤ K * ((i : ℝ) + 2) ^ (3 : ℕ) := by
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
  have hphase : (1 + phaseValue c i (ψ 0)) ^ ε ≤ K * ((i : ℝ) + 2) ^ (3 : ℕ) := by
    have h1 : (1 + phaseValue c i (ψ 0)) ^ ε ≤ K / ‖dyn c (i + 1)‖ := by
      rw [le_div_iff₀ hdyn_pos, mul_comm]
      exact hj.mixed
    have hinv_eq : ‖(dyn c (i + 1))⁻¹‖ = ‖dyn c (i + 1)‖⁻¹ := norm_inv _
    rw [hinv_eq] at hinv_le
    have hK_nonneg : 0 ≤ K := le_trans (norm_nonneg _) (joint_dyn_succ_le hε hj)
    calc (1 + phaseValue c i (ψ 0)) ^ ε
        ≤ K * ‖dyn c (i + 1)‖⁻¹ := by rwa [div_eq_mul_inv] at h1
      _ ≤ K * ((i : ℝ) + 2) ^ (3 : ℕ) := mul_le_mul_of_nonneg_left hinv_le hK_nonneg
  exact ⟨hlow, joint_dyn_succ_le hε hj, hphase⟩

/-- **Universal-constant frequent `Joint` returns with `‖dyn c (i + 1)‖ ≤ K` and polynomial phase cap:** -/
public theorem infiniteReturns_frequently_joint_dyn_and_phase :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
        ∃ᶠ i : ℕ in atTop,
          ‖critical i c‖ < δ ∧
          1 / ((i : ℝ) + 2) ^ (3 : ℕ) ≤ ‖dyn c (i + 1)‖ ∧
          ‖dyn c (i + 1)‖ ≤ K ∧
          ∃ r ψ, Carve.Joint c i ε K r ψ ∧
            (1 + phaseValue c i (ψ 0)) ^ ε ≤ K * ((i : ℝ) + 2) ^ (3 : ℕ) := by
  obtain ⟨ε, K, hε, hK, hmix⟩ := Carve.mixed_return
  refine ⟨ε, K, hε, hK, fun c s δ hδ ↦ (hmix c s δ hδ).mono ?_⟩
  rintro i ⟨hcrit, r, ψ, hj⟩
  obtain ⟨hlow, hup, hphase⟩ := joint_phase_poly_cap s hε hj
  exact ⟨hcrit, hlow, hup, r, ψ, hj, hphase⟩

/-- **Universal-constant frequent `Buffered` returns with explicit `Buffered.margin` bound:** -/
public theorem infiniteReturns_frequently_buffered_margin :
    ∃ τ σ α C : ℝ, 0 < τ ∧ Carve.Short σ τ ∧ Carve.Saving α C ∧
      ∀ c : ℂ, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
        ∃ᶠ i : ℕ in atTop,
          ‖critical i c‖ < δ ∧
          ∃ R f g v w, 0 < R ∧ Carve.Buffered c i f g v R τ σ α C w ∧
            w ^ 2 ≤ 4 * Carve.limit C * (1 - ‖v‖) ^ 2 := by
  obtain ⟨τ, σ, α, C, hτ, hshort, hsav, hfreq⟩ := Carve.frequent_buffered
  refine ⟨τ, σ, α, C, hτ, hshort, hsav, fun c s δ hδ ↦ (hfreq c s δ hδ).mono ?_⟩
  rintro i ⟨hcrit, R, f, g, v, w, hR, hb⟩
  exact ⟨hcrit, R, f, g, v, w, hR, hb, hb.margin hsav⟩

/-- **Half A + `Joint` returns: two-sided `η ≤ ‖dyn c (i + 1)‖ ≤ K` pinch, `‖dyn c i‖ ≥ η / (2‖critical i c‖)`, and uniform phase cap `(1 + phaseValue)^ε ≤ K / η`:** -/
public theorem infiniteReturns_halfA_frequently_joint_uniform_phase :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ c : ℂ, ∀ η : ℝ, InfiniteReturns c → 0 < η → (∀ m : ℕ, η ≤ ‖dyn c m‖) →
        ∀ δ : ℝ, 0 < δ →
          ∃ᶠ i : ℕ in atTop,
            ‖critical i c‖ < δ ∧
            η ≤ ‖dyn c (i + 1)‖ ∧
            ‖dyn c (i + 1)‖ ≤ K ∧
            η / (2 * ‖critical i c‖) ≤ ‖dyn c i‖ ∧
            ∃ r ψ, Carve.Joint c i ε K r ψ ∧
              (1 + phaseValue c i (ψ 0)) ^ ε ≤ K / η := by
  obtain ⟨ε, K, hε, hK, hmix⟩ := Carve.mixed_return
  refine ⟨ε, K, hε, hK, fun c η s hη hlower δ hδ ↦ (hmix c s δ hδ).mono ?_⟩
  rintro i ⟨hcrit, r, ψ, hj⟩
  have hlow_succ : η ≤ ‖dyn c (i + 1)‖ := hlower (i + 1)
  have hup_succ : ‖dyn c (i + 1)‖ ≤ K := joint_dyn_succ_le hε hj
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
  have hphase : (1 + phaseValue c i (ψ 0)) ^ ε ≤ K / η := by
    rw [le_div_iff₀ hη, mul_comm]
    have h1 := mul_le_mul_of_nonneg_right hlow_succ
      (zero_le_one.trans (one_le_one_add_phaseValue_rpow (c := c) (i := i) (x := ψ 0) hε))
    exact h1.trans hj.mixed
  exact ⟨hcrit, hlow_succ, hup_succ, hdyn_i, r, ψ, hj, hphase⟩

/-- **Quantitative cancellation on Half A + `hidden`:**
If `InfiniteReturns c`, `∀ m, η ≤ ‖dyn c m‖`, and `c ∈ hidden` (`ball c R ⊆ hidden`), then
for every `δ > 0`, there are infinitely many `i` with `‖critical i c‖ < δ` and
`‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ≤ (8 / (R * η)) * ‖critical i c‖`. -/
public theorem infiniteReturns_halfA_hidden_frequently_sum_inv_dyn_linear_in_critical
    {c : ℂ} {η R δ : ℝ} (s : InfiniteReturns c) (hη : 0 < η) (hlower : ∀ m : ℕ, η ≤ ‖dyn c m‖)
    (hR : 0 < R) (hball : ball c R ⊆ hidden) (hδ : 0 < δ) :
    ∃ᶠ i : ℕ in atTop,
      ‖critical i c‖ < δ ∧
      ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ ≤ (8 / (R * η)) * ‖critical i c‖ := by
  obtain ⟨ε, K, hε, hK, hfreq⟩ := infiniteReturns_halfA_frequently_joint_uniform_phase
  have hsubM : ball c R ⊆ M := hball.trans (fun _ hx ↦ interior_subset hx.1)
  refine (hfreq c η s hη hlower δ hδ).mono ?_
  rintro i ⟨hcrit, _, _, hdyn_i, _⟩
  refine ⟨hcrit, ?_⟩
  have hd_ne : dyn c i ≠ 0 := s.nonzero i
  have hd_pos : 0 < ‖dyn c i‖ := norm_pos_iff.mpr hd_ne
  have hratio : ‖∑ j ∈ Finset.range (i + 1), (dyn c j)⁻¹‖ =
      ‖deriv (critical i) c‖ / ‖dyn c i‖ := by
    rw [← norm_div, ratio_up_to hd_ne]
  have hcap : ‖deriv (critical i) c‖ ≤ 4 / R := CenterCount.interior_cap hsubM hR i
  have hcrit_pos : 0 < ‖critical i c‖ := by
    have hdyn_succ_eq : ‖dyn c (i + 1)‖ = 2 * ‖critical i c‖ * ‖dyn c i‖ := by
      rw [dyn_succ, norm_mul, norm_mul, Complex.norm_ofNat]
    by_contra h0
    have hze : ‖critical i c‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [hze, mul_zero, zero_mul] at hdyn_succ_eq
    linarith [hlower (i + 1)]
  rw [hratio, div_le_iff₀ hd_pos]
  have hmul : 4 / R ≤ (8 / (R * η)) * ‖critical i c‖ * ‖dyn c i‖ := by
    have h1 := mul_le_mul_of_nonneg_left hdyn_i (by positivity : (0 : ℝ) ≤ (8 / (R * η)) * ‖critical i c‖)
    have heq : (8 / (R * η)) * ‖critical i c‖ * (η / (2 * ‖critical i c‖)) = 4 / R := by
      field_simp [hR.ne', hη.ne', hcrit_pos.ne']
      ring
    linarith
  exact hcap.trans hmul

/-- **A.e. simultaneous `Joint` + `SlowRate` returns on `InfiniteReturns`:** -/
public theorem infiniteReturns_ae_frequently_joint_and_slowRate :
    ∃ K : ℝ, 0 < K ∧
      ∀ᵐ c : ℂ ∂volume, InfiniteReturns c →
        ∀ δ ε' : ℝ, 0 < δ → 0 < ε' →
          ∃ᶠ i : ℕ in atTop,
            ‖critical i c‖ < δ ∧
            ‖dyn c (i + 1)‖ ≤ K ∧
            ‖deriv (critical i) c‖ ≤ Real.exp (ε' * (i : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨ε, K, hε, hK, hfreq⟩ := infiniteReturns_frequently_joint_dyn_and_phase
  refine ⟨K, hK, ?_⟩
  filter_upwards [infiniteReturns_ae_deriv_and_sum_inv_dyn_subexp_two_thirds] with c hc s δ ε' hδ hε'
  have hsr := (hc s ε' hε').1
  have hj := hfreq c s δ hδ
  exact (hj.and_eventually hsr).mono fun i ⟨⟨hcrit, _, hup, _⟩, hderiv⟩ ↦ ⟨hcrit, hup, hderiv⟩

end
end MandelbrotArea.Periods
