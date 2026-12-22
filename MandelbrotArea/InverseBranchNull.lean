module

public import MandelbrotArea.PostcriticalTransversalityNull
public import MandelbrotArea.RadialGrowth
import Ray.Koebe.Koebe
import Ray.Schwarz.Mobius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inverse-Branch Koebe Distortion and Zero-Area Criterion for InfiniteReturns

Directly connects univalent inverse branches of `(quad w)^[q]` to
`PostcriticalTransversalityNull` for swarm goal `goal:c54b1e8f`:

1. `koebe_deriv_lower`: sharp Koebe lower derivative bound
   `‖deriv g 0‖ * (1 - ‖z‖) / (1 + ‖z‖)^3 ≤ ‖deriv g z‖` on `ball 0 1`,
   derived cleanly from `Univalent.derivative_radial` and `mobius`.
2. `postcritical_bound_of_univalent_inverse_branch`: any univalent inverse branch
   `g` of `(quad w)^[q]` on `ball (critical q w) Δ` with `g (critical q w) = w`
   and `1 / 78 ≤ Δ * ‖dyn w q‖` automatically supplies the postcritical bound
   `‖deriv ((quad w)^[q]) u‖ ≤ 7 * ‖dyn w q‖` on `closedBall w (1 / (16 * (7 * ‖dyn w q‖)^2))`.
3. `infiniteReturns_inverse_branch_null`: unconditional zero-area criterion on
   `MandelbrotArea.Periods.Renorm.InfiniteReturns` requiring only univalent inverse
   branches, the return-product bound `‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * C_d)`,
   and a scale-natural linear value bound on `critical q`.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

open Renorm

/-- Sharp Koebe lower derivative bound on the unit disk:
for any analytic injective `g : ℂ → ℂ` on `ball 0 1` and `‖z‖ < 1`,
`‖deriv g 0‖ * (1 - ‖z‖) / (1 + ‖z‖)^3 ≤ ‖deriv g z‖`. -/
public theorem koebe_deriv_lower {g : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticOnNhd ℂ g (ball 0 1)) (hinj : InjOn g (ball 0 1)) (hz : ‖z‖ < 1) :
    ‖deriv g 0‖ * (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv g z‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  let h : ℂ → ℂ := g ∘ mobius z
  have hma : AnalyticOnNhd ℂ (mobius z) (ball 0 1) :=
    (contDiffOn_mobius hz).analyticOnNhd isOpen_ball
  have hha : AnalyticOnNhd ℂ h (ball 0 1) := ha.comp hma (mapsTo_mobius hz)
  have hhinj : InjOn h (ball 0 1) := hinj.comp (injOn_mobius hz) (mapsTo_mobius hz)
  have h1m : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have h1p : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have h1m2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hne : ((‖z‖ : ℂ) ^ 2 - 1) ≠ 0 := by
    have hreal : ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    simpa using hreal
  have hnorm_e : ‖((‖z‖ : ℂ) ^ 2 - 1)‖ = 1 - ‖z‖ ^ 2 := by
    have hcast : ((‖z‖ : ℂ) ^ 2 - 1) = ((‖z‖ ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have dh0 : ‖deriv h 0‖ = ‖deriv g z‖ * (1 - ‖z‖ ^ 2) := by
    have hd : deriv h 0 = deriv g z * (‖z‖ ^ 2 - 1) := by
      change deriv (g ∘ mobius z) 0 = _
      rw [deriv_comp 0
        (by rw [mobius_zero]; exact (ha z (by simpa [mem_ball_zero_iff] using hz)).differentiableAt)
        ((hma 0 (mem_ball_self one_pos)).differentiableAt),
        mobius_zero, deriv_mobius_zero hz]
    rw [hd, norm_mul, hnorm_e]
  have dhz : ‖deriv h z‖ = ‖deriv g 0‖ / (1 - ‖z‖ ^ 2) := by
    have hd : deriv h z = deriv g 0 * ((‖z‖ : ℂ) ^ 2 - 1)⁻¹ := by
      change deriv (g ∘ mobius z) z = _
      rw [deriv_comp z
        (by rw [mobius_self]; exact (ha 0 (mem_ball_self one_pos)).differentiableAt)
        ((hma z (by simpa [mem_ball_zero_iff] using hz)).differentiableAt),
        mobius_self, deriv_mobius_self hz]
    rw [hd, norm_mul, norm_inv, hnorm_e, div_eq_mul_inv]
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    simp [u, div_self (norm_ne_zero_iff.mpr hz0)]
  have huz : u * (‖z‖ : ℂ) = z := div_mul_cancel₀ z (by simp [hz0])
  have hrad := Univalent.derivative_radial hha hhinj hu (norm_nonneg z) hz
  rw [huz, dhz, dh0] at hrad
  have hfactor : (1 - ‖z‖) / (1 + ‖z‖) ^ 3 * ((1 - ‖z‖ ^ 2) ^ 2 * (1 + ‖z‖) / (1 - ‖z‖) ^ 3) = 1 := by
    field_simp [h1m.ne', h1p.ne']
    ring
  have hmul : ‖deriv g 0‖ ≤ ‖deriv g z‖ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 + ‖z‖) / (1 - ‖z‖) ^ 3) := by
    have h1 := (div_le_iff₀ h1m2).mp hrad
    have h2 : ‖deriv g z‖ * (1 - ‖z‖ ^ 2) * (1 + ‖z‖) / (1 - ‖z‖) ^ 3 * (1 - ‖z‖ ^ 2) =
        ‖deriv g z‖ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 + ‖z‖) / (1 - ‖z‖) ^ 3) := by ring
    linarith
  have hpos : 0 ≤ (1 - ‖z‖) / (1 + ‖z‖) ^ 3 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hmul hpos
  have h4 : ‖deriv g z‖ * ((1 - ‖z‖ ^ 2) ^ 2 * (1 + ‖z‖) / (1 - ‖z‖) ^ 3) *
      ((1 - ‖z‖) / (1 + ‖z‖) ^ 3) = ‖deriv g z‖ := by
    rw [mul_assoc, mul_comm ((1 - ‖z‖ ^ 2) ^ 2 * (1 + ‖z‖) / (1 - ‖z‖) ^ 3), hfactor, mul_one]
  rw [h4, ← mul_div_assoc] at h3
  exact h3

private lemma quad_iterate_differentiable'' (w : ℂ) (q : ℕ) :
    Differentiable ℂ ((quad w)^[q]) := by
  induction q with
  | zero => exact differentiable_id
  | succ q ih =>
    have hstep : (quad w)^[q + 1] = fun z ↦ ((quad w)^[q] z) ^ 2 + w := by
      funext z
      rw [Function.iterate_succ_apply']
      rfl
    rw [hstep]
    exact (ih.pow 2).add (differentiable_const w)

/-- From a univalent inverse branch `g` of `(quad w)^[q]` on `ball (critical q w) Δ`
with `g (critical q w) = w` and `1 / 78 ≤ Δ * ‖dyn w q‖`, Koebe 1/4 + Koebe distortion
automatically give the postcritical bound `‖deriv ((quad w)^[q]) u‖ ≤ M_d` on
`closedBall w (1 / (16 * M_d^2))` for any `M_d ≥ 7 * ‖dyn w q‖`. -/
public theorem postcritical_bound_of_univalent_inverse_branch {w : ℂ} {q : ℕ} {Δ M_d : ℝ}
    {g : ℂ → ℂ}
    (hΔ : 0 < Δ) (hdyn : dyn w q ≠ 0)
    (hM_ge : 7 * ‖dyn w q‖ ≤ M_d)
    (hsize : 1 / 78 ≤ Δ * ‖dyn w q‖)
    (hga : AnalyticOnNhd ℂ g (ball (critical q w) Δ))
    (hginj : InjOn g (ball (critical q w) Δ))
    (hg0 : g (critical q w) = w)
    (hinv : ∀ y ∈ ball (critical q w) Δ, (quad w)^[q] (g y) = y) :
    ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)), ‖deriv ((quad w)^[q]) u‖ ≤ M_d := by
  have hdyn_pos : 0 < ‖dyn w q‖ := norm_pos_iff.mpr hdyn
  have hM_pos : 0 < M_d := by linarith
  have hchain : ∀ y ∈ ball (critical q w) Δ,
      deriv ((quad w)^[q]) (g y) * deriv g y = 1 := by
    intro y hy
    have hev : ((quad w)^[q] ∘ g) =ᶠ[𝓝 y] id := by
      filter_upwards [isOpen_ball.mem_nhds hy] with x hx
      exact hinv x hx
    have hcomp := (quad_iterate_differentiable'' w q (g y)).hasDerivAt.comp y
      ((hga y hy).differentiableAt.hasDerivAt)
    have hid : HasDerivAt ((quad w)^[q] ∘ g) 1 y := (hasDerivAt_id y).congr_of_eventuallyEq hev
    exact hcomp.unique hid
  have hdg0_norm : ‖deriv g (critical q w)‖ = ‖dyn w q‖⁻¹ := by
    have h0 := hchain (critical q w) (mem_ball_self hΔ)
    rw [hg0] at h0
    have hd_eq : deriv ((quad w)^[q]) w = dyn w q := (state w w q).2.deriv
    rw [hd_eq] at h0
    have hnorm := congrArg norm h0
    rw [norm_mul, norm_one] at hnorm
    exact eq_inv_of_mul_eq_one_right hnorm
  -- Koebe 1/4 on the half-disk ball (critical q w) (Δ / 2)
  have hhalf_sub : ball (critical q w) (Δ / 2) ⊆ ball (critical q w) Δ :=
    ball_subset_ball (by linarith)
  have hkq := koebe_quarter' (hga.mono hhalf_sub) (hginj.mono hhalf_sub)
  rw [hg0, hdg0_norm] at hkq
  have hrad_lt : 1 / (16 * M_d ^ 2) < (Δ / 2) * ‖dyn w q‖⁻¹ / 4 := by
    have hMsq : 49 * ‖dyn w q‖ ^ 2 ≤ M_d ^ 2 := by nlinarith
    have h1 : 1 / (16 * M_d ^ 2) ≤ 1 / (784 * ‖dyn w q‖ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : 1 / (784 * ‖dyn w q‖ ^ 2) < 1 / (624 * ‖dyn w q‖ ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 1 / (624 * ‖dyn w q‖ ^ 2) ≤ (Δ / 2) * ‖dyn w q‖⁻¹ / 4 := by
      have hsimp : (Δ / 2) * ‖dyn w q‖⁻¹ / 4 = (Δ * ‖dyn w q‖) / (8 * ‖dyn w q‖ ^ 2) := by
        field_simp [hdyn_pos.ne']
        ring
      rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  intro u hu
  have hu_ball : u ∈ ball w ((Δ / 2) * ‖dyn w q‖⁻¹ / 4) :=
    closedBall_subset_ball hrad_lt hu
  obtain ⟨y, hy_half, rfl⟩ := hkq hu_ball
  -- Rescale g to the unit disk to apply koebe_deriv_lower
  let G : ℂ → ℂ := fun ζ ↦ g (critical q w + (Δ : ℂ) * ζ)
  have hG_ana : AnalyticOnNhd ℂ G (ball 0 1) := by
    intro ζ hζ
    have hmap : critical q w + (Δ : ℂ) * ζ ∈ ball (critical q w) Δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hΔ.le]
      have hζ1 : ‖ζ‖ < 1 := by simpa [mem_ball_zero_iff] using hζ
      nlinarith
    have hlin : AnalyticAt ℂ (fun x : ℂ ↦ critical q w + (Δ : ℂ) * x) ζ :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (hga _ hmap).comp_of_eq hlin rfl
  have hG_inj : InjOn G (ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have hm1 : critical q w + (Δ : ℂ) * ζ₁ ∈ ball (critical q w) Δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hΔ.le]
      have h1 : ‖ζ₁‖ < 1 := by simpa [mem_ball_zero_iff] using hζ₁
      nlinarith
    have hm2 : critical q w + (Δ : ℂ) * ζ₂ ∈ ball (critical q w) Δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hΔ.le]
      have h2 : ‖ζ₂‖ < 1 := by simpa [mem_ball_zero_iff] using hζ₂
      nlinarith
    have harg := hginj hm1 hm2 heq
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    exact mul_left_cancel₀ hΔc (add_left_cancel harg)
  let ζ : ℂ := (y - critical q w) / (Δ : ℂ)
  have hζ_lt : ‖ζ‖ < 1 / 2 := by
    dsimp only [ζ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le, div_lt_iff₀ hΔ]
    have hy_d : ‖y - critical q w‖ < Δ / 2 := by simpa [mem_ball, dist_eq_norm] using hy_half
    linarith
  have hζ_lt1 : ‖ζ‖ < 1 := by linarith
  have hmap_ζ : critical q w + (Δ : ℂ) * ζ = y := by
    dsimp only [ζ]
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    rw [mul_div_cancel₀ _ hΔc, add_sub_cancel]
  have hdG : ∀ x ∈ ball (0 : ℂ) 1,
      deriv G x = deriv g (critical q w + (Δ : ℂ) * x) * (Δ : ℂ) := by
    intro x hx
    have hmap : critical q w + (Δ : ℂ) * x ∈ ball (critical q w) Δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hΔ.le]
      have hx1 : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx
      nlinarith
    have hinner : HasDerivAt (fun t : ℂ ↦ critical q w + (Δ : ℂ) * t) (Δ : ℂ) x := by
      simpa using (hasDerivAt_id x |>.const_mul (Δ : ℂ)).const_add (critical q w)
    exact ((hga _ hmap).differentiableAt.hasDerivAt.comp x hinner).deriv
  have hlow := koebe_deriv_lower hG_ana hG_inj hζ_lt1
  rw [hdG 0 (mem_ball_self one_pos), mul_zero, add_zero,
    hdG ζ (by simpa [mem_ball_zero_iff] using hζ_lt1), hmap_ζ,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ.le, hdg0_norm] at hlow
  have h427 : (4 / 27 : ℝ) ≤ (1 - ‖ζ‖) / (1 + ‖ζ‖) ^ 3 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : (1 + ‖ζ‖) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    nlinarith [norm_nonneg ζ]
  have hdg_low : (4 / 27 : ℝ) * ‖dyn w q‖⁻¹ ≤ ‖deriv g y‖ := by
    have h1 : (4 / 27 : ℝ) * (‖dyn w q‖⁻¹ * Δ) ≤ ‖deriv g y‖ * Δ := by
      calc (4 / 27 : ℝ) * (‖dyn w q‖⁻¹ * Δ)
          ≤ ((1 - ‖ζ‖) / (1 + ‖ζ‖) ^ 3) * (‖dyn w q‖⁻¹ * Δ) :=
            mul_le_mul_of_nonneg_right h427 (by positivity)
        _ = ‖dyn w q‖⁻¹ * Δ * (1 - ‖ζ‖) / (1 + ‖ζ‖) ^ 3 := by ring
        _ ≤ ‖deriv g y‖ * Δ := hlow
    have h2 : (4 / 27 : ℝ) * ‖dyn w q‖⁻¹ * Δ ≤ ‖deriv g y‖ * Δ := by linarith
    exact le_of_mul_le_mul_right h2 hΔ
  have hprod := congrArg norm (hchain y (hhalf_sub hy_half))
  rw [norm_mul, norm_one] at hprod
  have hdgy_pos : 0 < ‖deriv g y‖ := lt_of_lt_of_le (by positivity) hdg_low
  have hinv_le : ‖deriv ((quad w)^[q]) (g y)‖ ≤ (27 / 4 : ℝ) * ‖dyn w q‖ := by
    have h1 : ‖deriv ((quad w)^[q]) (g y)‖ * ((4 / 27 : ℝ) * ‖dyn w q‖⁻¹) ≤ 1 := by
      calc ‖deriv ((quad w)^[q]) (g y)‖ * ((4 / 27 : ℝ) * ‖dyn w q‖⁻¹)
          ≤ ‖deriv ((quad w)^[q]) (g y)‖ * ‖deriv g y‖ :=
            mul_le_mul_of_nonneg_left hdg_low (norm_nonneg _)
        _ = 1 := hprod
    have hpos_f : 0 < (4 / 27 : ℝ) * ‖dyn w q‖⁻¹ := by positivity
    have h2 := (le_div_iff₀ hpos_f).mpr h1
    have hsimp : 1 / ((4 / 27 : ℝ) * ‖dyn w q‖⁻¹) = (27 / 4 : ℝ) * ‖dyn w q‖ := by
      field_simp [hdyn_pos.ne']
    linarith
  linarith

/-- Unconditional inverse-branch zero-area criterion for `InfiniteReturns`
(directly targeting `goal:c54b1e8f`): parameters admitting arbitrarily small scales
with univalent inverse branches of `(quad w)^[q]` on `ball (critical q w) Δ`
(`1 / 78 ≤ Δ * ‖dyn w q‖`), return-product bound `‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * C_d)`,
and a scale-natural linear value bound on `critical q` form a planar Lebesgue measure zero set. -/
public theorem infiniteReturns_inverse_branch_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C₀ C_d K : ℝ, 1 ≤ C₀ ∧ 1 ≤ C_d ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (Δ : ℝ),
          0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
          let M_d : ℝ := 7 * C_d * ‖dyn c q‖
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧
          (∀ w ∈ closedBall c R, dyn w q ≠ 0 ∧ ‖dyn w q‖ ≤ C_d * ‖dyn c q‖ ∧
            1 / 78 ≤ Δ * ‖dyn w q‖ ∧
            ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (critical q w) Δ) ∧
              InjOn g (ball (critical q w) Δ) ∧ g (critical q w) = w ∧
              ∀ y ∈ ball (critical q w) Δ, (quad w)^[q] (g y) = y) ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * C_d) ∧
          (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_postcritical_value_null
  obtain ⟨hinf, C₀, C_d, K, hC₀, hCd, hK, hex⟩ := h
  refine And.intro hinf ⟨C₀, K, hC₀, hK, fun δ hδ ↦ ?_⟩
  obtain ⟨q, Δ, hΔ, hL, hRδ, hbranch, hprod, hval⟩ := hex δ hδ
  have hdyn_c : dyn c q ≠ 0 := hinf.nonzero q
  have hdyn_c_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr hdyn_c
  let M_d : ℝ := 7 * C_d * ‖dyn c q‖
  have hM_pos : 0 < M_d := by positivity
  refine ⟨q, M_d, hM_pos, hL, hRδ, ?_, ?_, hval⟩
  · intro w hw
    obtain ⟨hdyn_w, hdw_le, hsize, g, hga, hginj, hg0, hinv⟩ := hbranch w hw
    have hM_ge : 7 * ‖dyn w q‖ ≤ M_d := by
      dsimp only [M_d]
      linarith
    exact postcritical_bound_of_univalent_inverse_branch hΔ hdyn_w hM_ge hsize hga hginj hg0 hinv
  · have hmul : ‖critical q c‖ * M_d = (7 * C_d) * (‖critical q c‖ * ‖dyn c q‖) := by
      dsimp only [M_d]; ring
    rw [hmul]
    have h1 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 7 * C_d by positivity)
    have h2 : (7 * C_d) * (K / (224 * C_d)) = K / 32 := by
      have hCne : C_d ≠ 0 := by linarith
      field_simp [hCne]
      ring
    linarith

end
end MandelbrotArea.Periods
