module

public import MandelbrotArea.QuadTransferRowCoverageParapuzzleBridge
public import MandelbrotArea.TargetDensity
public import MandelbrotArea.ConformalModulus

/-!
# Pass 74: `TargetDensity` Uniform Target-Radius Obstructions, Concrete Parapuzzle Linear-Modulus Nullity (Avila–Moreira Lemma B.2), and Unit Ball-Density on `hidden`

This module combines Pass 73 (`QuadTransferRowCoverageParapuzzleBridge`), `TargetDensity`,
and `ConformalModulus` using only prebuilt `.olean` imports:

1. **`TargetDensity` × `RowCoverage` target-radius obstructions & zero-area carving (unconditional):**
   - `not_ample_eventually_target_radius_lt_add`: on every `¬Ample c`, `r > 0`, `ε > 0`,
     eventually for all periods `n`, all hyperbolic centers `b` of period `n`, and ALL `k : ℕ`,
     `inradius b ≤ ReturnRatio.radius b k ∧ ReturnRatio.radius b k < r * dist c b.val + ε`.
   - `not_ample_eventually_target_radius_lt_eventually_k`: on every `¬Ample c` and `r > 0`,
     eventually for all periods `n` and all centers `b` of period `n`,
     `∀ᶠ k : ℕ in atTop, ReturnRatio.radius b k < r * dist c b.val` (no additive `ε`, via `TargetDensity.radius_limit`).
   - `infiniteReturns_target_radius_ratio_null`: unconditional `volume = 0` for `InfiniteReturns`
     parameters with `r * dist c b.val ≤ ReturnRatio.radius b k` for infinitely many periods `n` and
     infinitely many `k`.
2. **Concrete parapuzzle linear-modulus nullity (Avila–Moreira Lemma B.2 on `parapuzzlePiece`):**
   - `infiniteReturns_parapuzzle_linear_roundModulus_null`: wires `ConformalModulus.null_of_linear_roundModulus`
     directly to concrete `parapuzzlePiece R Γ k c` inside `paramEquipotential (R 0)`, proving
     `volume (limsup E atTop) = 0` whenever `E k ∩ parapuzzlePiece R Γ k c` is separated by a
     round annulus of linearly growing modulus `roundModulus (r k c) (R' k c) ≥ δ * k`.
   - `infiniteReturns_inter_parapuzzle_linear_roundModulus_null`: immediate specialization to
     `volume ({c | InfiniteReturns c} ∩ limsup E atTop) = 0`.
3. **Unit ball-density obstruction on `hidden` (unconditional):**
   - `hidden_small_ball_areaRatio_eq_one`: every `c ∈ hidden` admits `ρ > 0` such that for every
     `0 < r ≤ ρ`, `Parapuzzle.areaRatio hidden (ball c r) = 1`.

Honest status: Theorems 3, 4, and 5 are unconditional zero-area criteria/sub-locus theorems;
unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0` remains open.
-/

open Filter MeasureTheory Metric Set Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Expansion Renorm.Visits Renorm.Recurrence Renorm.Contraction Rigidity
open ReturnRatio ReturnJet Parapuzzle

/-- **Period-uniform target-radius bound on `¬Ample c` for ALL `k : ℕ` (combining Pass 73 with `TargetDensity.uniform_radius`):** -/
public theorem not_ample_eventually_target_radius_lt_add {c : ℂ} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hna : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ↑centers, index b = n → ∀ k : ℕ,
      inradius b ≤ ReturnRatio.radius b k ∧ ReturnRatio.radius b k < r * dist c b.val + ε := by
  obtain ⟨L, hL⟩ := ReturnRatio.uniform_radius hε
  filter_upwards [not_ample_eventually_inradius_lt_mul_dist hr hna, eventually_ge_atTop L] with
    n hn hnL b hb k
  have hprod : L ≤ (index b + 1) * (k + 2) := by
    rw [hb]
    nlinarith
  obtain ⟨hlow, hup⟩ := hL b k hprod
  have hinrad := hn b hb
  exact ⟨hlow, by linarith⟩

/-- **Exact multiplicative target-radius bound on `¬Ample c` (for eventually all `k`, via `TargetDensity.radius_limit`):** -/
public theorem not_ample_eventually_target_radius_lt_eventually_k {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hna : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ↑centers, index b = n →
      ∀ᶠ k : ℕ in atTop, ReturnRatio.radius b k < r * dist c b.val := by
  filter_upwards [not_ample_eventually_inradius_lt_mul_dist hr hna] with n hn b hb
  have hinrad : infDist b.val Mᶜ < r * dist c b.val := hn b hb
  exact (ReturnRatio.radius_limit b).eventually (gt_mem_nhds hinrad)

/-- **Unconditional zero-area theorem for `InfiniteReturns` parameters with `r * dist c b.val ≤ ReturnRatio.radius b k` for infinitely many periods `n` and infinitely many `k`:** -/
public theorem infiniteReturns_target_radius_ratio_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ᶠ n : ℕ in atTop, ∃ b : ↑centers, index b = n ∧
          ∃ᶠ k : ℕ in atTop, r * dist c b.val ≤ ReturnRatio.radius b k} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) ample_null
  obtain ⟨s, r, hr, hfreq⟩ := h
  refine ⟨s.exceptional_mem.1, ?_⟩
  by_contra hna
  have hobs := not_ample_eventually_target_radius_lt_eventually_k hr hna
  obtain ⟨n, ⟨b, hb, hfreq_k⟩, hn⟩ := (hfreq.and_eventually hobs).exists
  obtain ⟨k, hge, hlt⟩ := (hfreq_k.and_eventually (hn b hb)).exists
  exact hlt.not_ge hge

/-- **Concrete Avila–Moreira Lemma B.2 on `parapuzzlePiece R Γ`:** -/
public theorem infiniteReturns_parapuzzle_linear_roundModulus_null
    {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {E : ℕ → Set ℂ}
    (hR_anti : Antitone R) (hΓ_closed : ∀ n, IsClosed (Γ n))
    (V : ℕ → ℂ → Set ℂ) (z : ℕ → ℂ → ℂ) (r R' : ℕ → ℂ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (k₀ : ℕ)
    (hE_dom : ∀ k ≥ k₀, ∀ c ∈ E k, c ∈ paramCutDomain R Γ k)
    (hE_sub : ∀ k ≥ k₀, ∀ c ∈ E k, E k ∩ parapuzzlePiece R Γ k c ⊆ V k c)
    (hV_ball : ∀ k ≥ k₀, ∀ c ∈ E k, V k c ⊆ ball (z k c) (r k c))
    (hball_U : ∀ k ≥ k₀, ∀ c ∈ E k, ball (z k c) (R' k c) ⊆ parapuzzlePiece R Γ k c)
    (hr_pos : ∀ k ≥ k₀, ∀ c ∈ E k, 0 < r k c)
    (hr_le : ∀ k ≥ k₀, ∀ c ∈ E k, r k c ≤ R' k c)
    (hmod : ∀ k ≥ k₀, ∀ c ∈ E k, δ * (k : ℝ) ≤ roundModulus (r k c) (R' k c)) :
    volume (limsup E atTop) = 0 := by
  refine null_of_linear_roundModulus (Λ₁ := paramEquipotential (R 0))
    (volume_paramEquipotential_ne_top (R 0)) (parapuzzlePiece R Γ) V z r R' hδ k₀
    (fun k hk c hc ↦ mem_parapuzzlePiece_self (hE_dom k hk c hc))
    (fun k _ c _ ↦ (parapuzzlePiece_subset_equipotential R Γ k c).trans
      (paramEquipotential_mono (hR_anti (Nat.zero_le k))))
    (fun k _ c _ ↦ isOpen_parapuzzlePiece (hΓ_closed k) c)
    (fun k _ c₁ _ c₂ _ ↦ parapuzzlePiece_laminar R Γ k c₁ c₂)
    hE_sub hV_ball hball_U hr_pos hr_le hmod

/-- **Specialization of concrete parapuzzle Lemma B.2 to `{c | InfiniteReturns c} ∩ limsup E atTop`:** -/
public theorem infiniteReturns_inter_parapuzzle_linear_roundModulus_null
    {R : ℕ → ℝ} {Γ : ℕ → Set ℂ} {E : ℕ → Set ℂ}
    (hR_anti : Antitone R) (hΓ_closed : ∀ n, IsClosed (Γ n))
    (V : ℕ → ℂ → Set ℂ) (z : ℕ → ℂ → ℂ) (r R' : ℕ → ℂ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (k₀ : ℕ)
    (hE_dom : ∀ k ≥ k₀, ∀ c ∈ E k, c ∈ paramCutDomain R Γ k)
    (hE_sub : ∀ k ≥ k₀, ∀ c ∈ E k, E k ∩ parapuzzlePiece R Γ k c ⊆ V k c)
    (hV_ball : ∀ k ≥ k₀, ∀ c ∈ E k, V k c ⊆ ball (z k c) (r k c))
    (hball_U : ∀ k ≥ k₀, ∀ c ∈ E k, ball (z k c) (R' k c) ⊆ parapuzzlePiece R Γ k c)
    (hr_pos : ∀ k ≥ k₀, ∀ c ∈ E k, 0 < r k c)
    (hr_le : ∀ k ≥ k₀, ∀ c ∈ E k, r k c ≤ R' k c)
    (hmod : ∀ k ≥ k₀, ∀ c ∈ E k, δ * (k : ℝ) ≤ roundModulus (r k c) (R' k c)) :
    volume ({c : ℂ | InfiniteReturns c} ∩ limsup E atTop) = 0 :=
  measure_mono_null inter_subset_right
    (infiniteReturns_parapuzzle_linear_roundModulus_null hR_anti hΓ_closed V z r R' hδ k₀
      hE_dom hE_sub hV_ball hball_U hr_pos hr_le hmod)

/-- **Every `c ∈ hidden` has exact unit ball-density `areaRatio hidden (ball c r) = 1` on all sufficiently small balls:** -/
public theorem hidden_small_ball_areaRatio_eq_one {c : ℂ} (hh : c ∈ hidden) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r ≤ ρ → areaRatio hidden (ball c r) = 1 := by
  have hopen : IsOpen hidden := isOpen_interior.sdiff isClosed_closure
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen c hh
  refine ⟨ρ, hρ, fun r hr hrρ ↦ ?_⟩
  have hsub : ball c r ⊆ hidden := (Metric.ball_subset_ball hrρ).trans hball
  have hinter : hidden ∩ ball c r = ball c r := inter_eq_right.mpr hsub
  have hpos : 0 < volume (ball c r) := Metric.measure_ball_pos volume c hr
  have hfin : volume (ball c r) ≠ ⊤ := (Metric.isBounded_ball.measure_lt_top).ne
  have hposR : 0 < (volume (ball c r)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  unfold areaRatio
  rw [hinter, div_self hposR.ne']

end
end MandelbrotArea.Periods
