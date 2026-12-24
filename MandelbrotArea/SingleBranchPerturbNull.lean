module

public import MandelbrotArea.InverseBranchNull
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Single-Parameter Inverse-Branch Perturbation and Thurston-Levin-Lyubich Identities

Eliminates the entire parameter-family of univalent inverse branches `g_w`
(together with `C_d`, `dyn w q ≠ 0`, `‖dyn w q‖ ≤ C_d * ‖dyn c q‖`, and
`1 / 78 ≤ Δ * ‖dyn w q‖`) from `infiniteReturns_inverse_branch_null` for
swarm goal `goal:c54b1e8f`:

1. `param_deriv_quad_iterate_rec`, `param_deriv_quad_iterate_div_eq_sum`, and
   `deriv_critical_div_dyn_eq_one_add_sum`: exact Thurston-Levin-Lyubich
   identities relating parameter derivatives of `(quad w)^[q] u` and
   `critical q w` to reciprocal sums of dynamical derivatives.
2. `postcritical_bound_of_single_inverse_branch_perturb`: from a **single**
   univalent inverse branch `g` of `(quad c)^[q]` on `ball (critical q c) Δ`
   at `c` alone plus a uniform perturbation bound `‖(quad w)^[q] (g y) - y‖ ≤ α * Δ`,
   Cauchy's estimate + `koebe_deriv_lower` + `koebe_quarter'` automatically
   supply the uniform postcritical bound `‖deriv ((quad w)^[q]) u‖ ≤ M_d` on
   `closedBall w (1 / (16 * M_d^2))` for all nearby parameters `w`.
3. `infiniteReturns_single_inverse_branch_perturb_null` and
   `infiniteReturns_single_inverse_branch_param_deriv_null`: unconditional
   zero-area criteria on `MandelbrotArea.Periods.Renorm.InfiniteReturns`
   requiring only a single-parameter univalent inverse branch at `c`.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real BigOperators

namespace MandelbrotArea.Periods
noncomputable section

open Renorm

private lemma quad_iterate_differentiable_z (w : ℂ) (q : ℕ) :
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

private lemma quad_iterate_differentiable_param (u : ℂ) (q : ℕ) :
    Differentiable ℂ (fun t : ℂ ↦ (quad t)^[q] u) := by
  induction q with
  | zero => exact differentiable_const u
  | succ q ih =>
    have hstep : (fun t : ℂ ↦ (quad t)^[q + 1] u) = fun t ↦ ((quad t)^[q] u) ^ 2 + t := by
      funext t
      rw [Function.iterate_succ_apply']
      rfl
    rw [hstep]
    exact (ih.pow 2).add differentiable_id

private lemma critical_eq_iterate (q : ℕ) (w : ℂ) : critical q w = (quad w)^[q] w := by
  induction q with
  | zero => simp [critical]
  | succ q ih =>
    simp only [critical, Function.iterate_succ_apply', quad]
    simpa [critical] using congrArg (fun z : ℂ ↦ z ^ 2) ih

/-- Exact recurrence for the parameter derivative of `t ↦ (quad t)^[q] u`. -/
public theorem param_deriv_quad_iterate_rec (w u : ℂ) (q : ℕ) :
    deriv (fun t : ℂ ↦ (quad t)^[q + 1] u) w =
      2 * (quad w)^[q] u * deriv (fun t : ℂ ↦ (quad t)^[q] u) w + 1 := by
  have hstep : (fun t : ℂ ↦ (quad t)^[q + 1] u) = fun t ↦ ((quad t)^[q] u) ^ 2 + t := by
    funext t
    rw [Function.iterate_succ_apply']
    rfl
  rw [hstep]
  have hd : HasDerivAt (fun t : ℂ ↦ (quad t)^[q] u)
      (deriv (fun t : ℂ ↦ (quad t)^[q] u) w) w :=
    (quad_iterate_differentiable_param u q w).hasDerivAt
  have hsq : HasDerivAt (fun t : ℂ ↦ ((quad t)^[q] u) ^ 2)
      (2 * ((quad w)^[q] u) ^ (2 - 1) * deriv (fun t : ℂ ↦ (quad t)^[q] u) w) w :=
    hd.pow 2
  have hadd : HasDerivAt (fun t : ℂ ↦ ((quad t)^[q] u) ^ 2 + t)
      (2 * ((quad w)^[q] u) ^ (2 - 1) * deriv (fun t : ℂ ↦ (quad t)^[q] u) w + 1) w :=
    hsq.add (hasDerivAt_id w)
  simpa using hadd.deriv

/-- Exact recurrence for the dynamical derivative of `(quad w)^[q]` at `u`. -/
public theorem dyn_deriv_quad_iterate_rec (w u : ℂ) (q : ℕ) :
    deriv ((quad w)^[q + 1]) u = 2 * (quad w)^[q] u * deriv ((quad w)^[q]) u := by
  have hstep : (quad w)^[q + 1] = fun z ↦ ((quad w)^[q] z) ^ 2 + w := by
    funext z
    rw [Function.iterate_succ_apply']
    rfl
  rw [hstep]
  have hd : HasDerivAt ((quad w)^[q]) (deriv ((quad w)^[q]) u) u :=
    (quad_iterate_differentiable_z w q u).hasDerivAt
  have hsq : HasDerivAt (fun z : ℂ ↦ ((quad w)^[q] z) ^ 2)
      (2 * ((quad w)^[q] u) ^ (2 - 1) * deriv ((quad w)^[q]) u) u :=
    hd.pow 2
  have hadd := hsq.add_const w
  simpa using hadd.deriv

/-- Thurston-Levin-Lyubich identity for the parameter derivative of `(quad w)^[q] u`:
whenever `deriv ((quad w)^[k]) u ≠ 0` for `1 ≤ k ≤ q`,
`deriv (fun t ↦ (quad t)^[q] u) w / deriv ((quad w)^[q]) u = ∑ k ∈ Icc 1 q, (deriv ((quad w)^[k]) u)⁻¹`. -/
public theorem param_deriv_quad_iterate_div_eq_sum (w u : ℂ) (q : ℕ)
    (hnonzero : ∀ k ∈ Finset.Icc 1 q, deriv ((quad w)^[k]) u ≠ 0) :
    deriv (fun t : ℂ ↦ (quad t)^[q] u) w / deriv ((quad w)^[q]) u =
      ∑ k ∈ Finset.Icc 1 q, (deriv ((quad w)^[k]) u)⁻¹ := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hne_prev : ∀ k ∈ Finset.Icc 1 q, deriv ((quad w)^[k]) u ≠ 0 := by
      intro k hk
      exact hnonzero k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2⟩)
    have hne_succ : deriv ((quad w)^[q + 1]) u ≠ 0 :=
      hnonzero (q + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos q, le_rfl⟩)
    have hrec_p := param_deriv_quad_iterate_rec w u q
    have hrec_d := dyn_deriv_quad_iterate_rec w u q
    have h2z_ne : 2 * (quad w)^[q] u ≠ 0 := by
      intro h0
      apply hne_succ
      rw [hrec_d, h0, zero_mul]
    have hIcc : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : q + 1 ∉ Finset.Icc 1 q := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, ← ih hne_prev]
    rw [hrec_p, add_div, hrec_d]
    have hcancel : (2 * (quad w)^[q] u * deriv (fun t : ℂ ↦ (quad t)^[q] u) w) /
        (2 * (quad w)^[q] u * deriv ((quad w)^[q]) u) =
        deriv (fun t : ℂ ↦ (quad t)^[q] u) w / deriv ((quad w)^[q]) u :=
      mul_div_mul_left _ _ h2z_ne
    rw [hcancel, ← hrec_d, one_div, add_comm]

/-- Exact Thurston-Levin-Lyubich identity for the critical orbit:
whenever `dyn w k ≠ 0` for `1 ≤ k ≤ q`,
`deriv (critical q) w / dyn w q = 1 + ∑ k ∈ Icc 1 q, (dyn w k)⁻¹`. -/
public theorem deriv_critical_div_dyn_eq_one_add_sum (w : ℂ) (q : ℕ)
    (hnonzero : ∀ k ∈ Finset.Icc 1 q, dyn w k ≠ 0) :
    deriv (critical q) w / dyn w q = 1 + ∑ k ∈ Finset.Icc 1 q, (dyn w k)⁻¹ := by
  induction q with
  | zero =>
    have hc0 : critical 0 = id := by
      funext t
      simp [critical]
    have hd0 : dyn w 0 = 1 := by
      have h : deriv ((quad w)^[0]) w = dyn w 0 := (state w w 0).2.deriv
      have h1 : deriv ((quad w)^[0]) w = 1 := by simp
      exact h.symm.trans h1
    rw [hc0, hd0]
    simp
  | succ q ih =>
    have hne_prev : ∀ k ∈ Finset.Icc 1 q, dyn w k ≠ 0 := by
      intro k hk
      exact hnonzero k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2⟩)
    have hne_succ : dyn w (q + 1) ≠ 0 :=
      hnonzero (q + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos q, le_rfl⟩)
    have hcrit_step : critical (q + 1) = fun t ↦ (critical q t) ^ 2 + t := by
      funext t
      rw [critical_eq_iterate (q + 1) t, critical_eq_iterate q t, Function.iterate_succ_apply']
      rfl
    have hcrit_diff : Differentiable ℂ (critical q) := by
      have hq : ∀ n : ℕ, Differentiable ℂ (critical n) := by
        intro n
        induction n with
        | zero =>
          have : critical 0 = id := by funext t; simp [critical]
          rw [this]; exact differentiable_id
        | succ n ihn =>
          have : critical (n + 1) = fun t ↦ (critical n t) ^ 2 + t := by
            funext t
            rw [critical_eq_iterate (n + 1) t, critical_eq_iterate n t,
              Function.iterate_succ_apply']
            rfl
          rw [this]; exact (ihn.pow 2).add differentiable_id
      exact hq q
    have hrec_c : deriv (critical (q + 1)) w =
        2 * critical q w * deriv (critical q) w + 1 := by
      rw [hcrit_step]
      have hd := (hcrit_diff w).hasDerivAt
      have hsq : HasDerivAt (fun t : ℂ ↦ (critical q t) ^ 2)
          (2 * (critical q w) ^ (2 - 1) * deriv (critical q) w) w := hd.pow 2
      have hadd : HasDerivAt (fun t : ℂ ↦ (critical q t) ^ 2 + t)
          (2 * (critical q w) ^ (2 - 1) * deriv (critical q) w + 1) w :=
        hsq.add (hasDerivAt_id w)
      simpa using hadd.deriv
    have hrec_d : dyn w (q + 1) = 2 * critical q w * dyn w q := by
      have hd1 : deriv ((quad w)^[q + 1]) w = dyn w (q + 1) := (state w w (q + 1)).2.deriv
      have hd0 : deriv ((quad w)^[q]) w = dyn w q := (state w w q).2.deriv
      rw [← hd1, ← hd0, critical_eq_iterate q w]
      exact dyn_deriv_quad_iterate_rec w w q
    have h2z_ne : 2 * critical q w ≠ 0 := by
      intro h0
      apply hne_succ
      rw [hrec_d, h0, zero_mul]
    have hIcc : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : q + 1 ∉ Finset.Icc 1 q := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, add_left_comm, ← ih hne_prev]
    rw [hrec_c, add_div, hrec_d]
    have hcancel : (2 * critical q w * deriv (critical q) w) /
        (2 * critical q w * dyn w q) = deriv (critical q) w / dyn w q :=
      mul_div_mul_left _ _ h2z_ne
    rw [hcancel, ← hrec_d, one_div, add_comm]

/-- Single-parameter inverse-branch perturbation theorem:
from a **single** univalent inverse branch `g` of `(quad c)^[q]` on
`ball (critical q c) Δ` with `g (critical q c) = c`, any nearby parameter `w`
satisfying `dist w c + 1 / (16 * M_d ^ 2) < Δ / (8 * ‖dyn c q‖)` and the
perturbation bound `‖(quad w)^[q] (g y) - y‖ ≤ α * Δ` on `ball (critical q c) Δ`
automatically satisfies the postcritical derivative bound
`‖deriv ((quad w)^[q]) u‖ ≤ M_d` on `closedBall w (1 / (16 * M_d ^ 2))`
for any `M_d ≥ 7 * (1 + 2 * α) * ‖dyn c q‖`. -/
public theorem postcritical_bound_of_single_inverse_branch_perturb
    {c w : ℂ} {q : ℕ} {Δ α M_d : ℝ} {g : ℂ → ℂ}
    (hΔ : 0 < Δ) (hα : 0 ≤ α) (hdyn : dyn c q ≠ 0)
    (hM_ge : 7 * (1 + 2 * α) * ‖dyn c q‖ ≤ M_d)
    (hrad : dist w c + 1 / (16 * M_d ^ 2) < Δ / (8 * ‖dyn c q‖))
    (hga : AnalyticOnNhd ℂ g (ball (critical q c) Δ))
    (hginj : InjOn g (ball (critical q c) Δ))
    (hg0 : g (critical q c) = c)
    (hinv : ∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y)
    (hpert : ∀ y ∈ ball (critical q c) Δ, ‖(quad w)^[q] (g y) - y‖ ≤ α * Δ) :
    ∀ u ∈ closedBall w (1 / (16 * M_d ^ 2)), ‖deriv ((quad w)^[q]) u‖ ≤ M_d := by
  have hdyn_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr hdyn
  have hM_pos : 0 < M_d := by nlinarith
  -- Compute ‖deriv g (critical q c)‖ = ‖dyn c q‖⁻¹
  have hchain_c : ∀ y ∈ ball (critical q c) Δ,
      deriv ((quad c)^[q]) (g y) * deriv g y = 1 := by
    intro y hy
    have hev : ((quad c)^[q] ∘ g) =ᶠ[𝓝 y] id := by
      filter_upwards [isOpen_ball.mem_nhds hy] with x hx
      exact hinv x hx
    have hcomp := (quad_iterate_differentiable_z c q (g y)).hasDerivAt.comp y
      ((hga y hy).differentiableAt.hasDerivAt)
    have hid : HasDerivAt ((quad c)^[q] ∘ g) 1 y := (hasDerivAt_id y).congr_of_eventuallyEq hev
    exact hcomp.unique hid
  have hdg0_norm : ‖deriv g (critical q c)‖ = ‖dyn c q‖⁻¹ := by
    have h0 := hchain_c (critical q c) (mem_ball_self hΔ)
    rw [hg0] at h0
    have hd_eq : deriv ((quad c)^[q]) c = dyn c q := (state c c q).2.deriv
    rw [hd_eq] at h0
    have hnorm := congrArg norm h0
    rw [norm_mul, norm_one] at hnorm
    exact eq_inv_of_mul_eq_one_right hnorm
  -- Koebe 1/4 on ball (critical q c) (Δ / 2)
  have hhalf_sub : ball (critical q c) (Δ / 2) ⊆ ball (critical q c) Δ :=
    ball_subset_ball (by linarith)
  have hkq := koebe_quarter' (hga.mono hhalf_sub) (hginj.mono hhalf_sub)
  rw [hg0, hdg0_norm] at hkq
  have hrad_eq : (Δ / 2) * ‖dyn c q‖⁻¹ / 4 = Δ / (8 * ‖dyn c q‖) := by
    field_simp [hdyn_pos.ne']
    ring
  rw [hrad_eq] at hkq
  -- Analyticity of F(y) = (quad w)^[q] (g y) - y on ball (critical q c) Δ
  let F : ℂ → ℂ := fun y ↦ (quad w)^[q] (g y) - y
  have hFa : AnalyticOnNhd ℂ F (ball (critical q c) Δ) := by
    intro y hy
    have hq_ana : AnalyticAt ℂ ((quad w)^[q]) (g y) :=
      ((quad_iterate_differentiable_z w q).differentiableOn.analyticOnNhd isOpen_univ)
        (g y) (mem_univ _)
    exact (hq_ana.comp (hga y hy)).sub analyticAt_id
  -- Take any u ∈ closedBall w (1 / (16 * M_d ^ 2))
  intro u hu
  have hu_c : u ∈ ball c (Δ / (8 * ‖dyn c q‖)) := by
    rw [mem_ball]
    have huw : dist u w ≤ 1 / (16 * M_d ^ 2) := mem_closedBall.mp hu
    have htri : dist u c ≤ dist u w + dist w c := dist_triangle u w c
    linarith
  obtain ⟨y, hy_half, rfl⟩ := hkq hu_c
  -- Step 1: Cauchy derivative estimate on closedBall y (Δ / 2) ⊆ ball (critical q c) Δ
  have hcb_sub : closedBall y (Δ / 2) ⊆ ball (critical q c) Δ := by
    intro z hz
    have hzy : dist z y ≤ Δ / 2 := mem_closedBall.mp hz
    have hyc : dist y (critical q c) < Δ / 2 := mem_ball.mp hy_half
    have htri : dist z (critical q c) ≤ dist z y + dist y (critical q c) :=
      dist_triangle z y (critical q c)
    rw [mem_ball]
    linarith
  have hF_diff : DiffContOnCl ℂ F (ball y (Δ / 2)) := by
    have hdiff_on : DifferentiableOn ℂ F (ball (critical q c) Δ) := hFa.differentiableOn
    have hsub_cl : closure (ball y (Δ / 2)) ⊆ ball (critical q c) Δ :=
      closure_ball_subset_closedBall.trans hcb_sub
    exact ⟨hdiff_on.mono (ball_subset_closedBall.trans hcb_sub),
      (hdiff_on.continuousOn).mono hsub_cl⟩
  have hF_deriv_le : ‖deriv F y‖ ≤ 2 * α := by
    have hcauchy : ‖deriv F y‖ ≤ (α * Δ) / (Δ / 2) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hF_diff
        (fun z hz ↦ hpert z (hcb_sub (sphere_subset_closedBall hz)))
    have hsimp : (α * Δ) / (Δ / 2) = 2 * α := by
      field_simp [hΔ.ne']
    linarith
  -- Compute deriv F y = deriv ((quad w)^[q]) (g y) * deriv g y - 1
  have hy_ball : y ∈ ball (critical q c) Δ := hhalf_sub hy_half
  have hF_hd : HasDerivAt F (deriv ((quad w)^[q]) (g y) * deriv g y - 1) y := by
    have hcomp := (quad_iterate_differentiable_z w q (g y)).hasDerivAt.comp y
      ((hga y hy_ball).differentiableAt.hasDerivAt)
    exact hcomp.sub (hasDerivAt_id y)
  have hprod_le : ‖deriv ((quad w)^[q]) (g y)‖ * ‖deriv g y‖ ≤ 1 + 2 * α := by
    have h1 : ‖deriv ((quad w)^[q]) (g y) * deriv g y - 1‖ ≤ 2 * α := by
      rw [← hF_hd.deriv]
      exact hF_deriv_le
    have h2 : ‖deriv ((quad w)^[q]) (g y) * deriv g y‖ ≤ 1 + 2 * α := by
      have htri := norm_sub_le (deriv ((quad w)^[q]) (g y) * deriv g y - 1) (-1)
      have hsimp : (deriv ((quad w)^[q]) (g y) * deriv g y - 1) - (-1) =
          deriv ((quad w)^[q]) (g y) * deriv g y := by ring
      rw [hsimp, norm_neg, norm_one] at htri
      linarith
    rwa [norm_mul] at h2
  -- Step 2: Koebe lower bound on ‖deriv g y‖ via koebe_deriv_lower
  let G : ℂ → ℂ := fun ζ ↦ g (critical q c + (Δ : ℂ) * ζ)
  have hG_ana : AnalyticOnNhd ℂ G (ball 0 1) := by
    intro ζ hζ
    have hmap : critical q c + (Δ : ℂ) * ζ ∈ ball (critical q c) Δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hΔ.le]
      have hζ1 : ‖ζ‖ < 1 := by simpa [mem_ball_zero_iff] using hζ
      nlinarith
    have hlin : AnalyticAt ℂ (fun x : ℂ ↦ critical q c + (Δ : ℂ) * x) ζ :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (hga _ hmap).comp_of_eq hlin rfl
  have hG_inj : InjOn G (ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have hm1 : critical q c + (Δ : ℂ) * ζ₁ ∈ ball (critical q c) Δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hΔ.le]
      have h1 : ‖ζ₁‖ < 1 := by simpa [mem_ball_zero_iff] using hζ₁
      nlinarith
    have hm2 : critical q c + (Δ : ℂ) * ζ₂ ∈ ball (critical q c) Δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hΔ.le]
      have h2 : ‖ζ₂‖ < 1 := by simpa [mem_ball_zero_iff] using hζ₂
      nlinarith
    have harg := hginj hm1 hm2 heq
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    exact mul_left_cancel₀ hΔc (add_left_cancel harg)
  let ζ : ℂ := (y - critical q c) / (Δ : ℂ)
  have hζ_lt : ‖ζ‖ < 1 / 2 := by
    dsimp only [ζ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le, div_lt_iff₀ hΔ]
    have hy_d : ‖y - critical q c‖ < Δ / 2 := by simpa [mem_ball, dist_eq_norm] using hy_half
    linarith
  have hζ_lt1 : ‖ζ‖ < 1 := by linarith
  have hmap_ζ : critical q c + (Δ : ℂ) * ζ = y := by
    dsimp only [ζ]
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    rw [mul_div_cancel₀ _ hΔc, add_sub_cancel]
  have hdG : ∀ x ∈ ball (0 : ℂ) 1,
      deriv G x = deriv g (critical q c + (Δ : ℂ) * x) * (Δ : ℂ) := by
    intro x hx
    have hmap : critical q c + (Δ : ℂ) * x ∈ ball (critical q c) Δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hΔ.le]
      have hx1 : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx
      nlinarith
    have hinner : HasDerivAt (fun t : ℂ ↦ critical q c + (Δ : ℂ) * t) (Δ : ℂ) x := by
      simpa using (hasDerivAt_id x |>.const_mul (Δ : ℂ)).const_add (critical q c)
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
  have hdg_low : (4 / 27 : ℝ) * ‖dyn c q‖⁻¹ ≤ ‖deriv g y‖ := by
    have h1 : (4 / 27 : ℝ) * (‖dyn c q‖⁻¹ * Δ) ≤ ‖deriv g y‖ * Δ := by
      calc (4 / 27 : ℝ) * (‖dyn c q‖⁻¹ * Δ)
          ≤ ((1 - ‖ζ‖) / (1 + ‖ζ‖) ^ 3) * (‖dyn c q‖⁻¹ * Δ) :=
            mul_le_mul_of_nonneg_right h427 (by positivity)
        _ = ‖dyn c q‖⁻¹ * Δ * (1 - ‖ζ‖) / (1 + ‖ζ‖) ^ 3 := by ring
        _ ≤ ‖deriv g y‖ * Δ := hlow
    have h2 : ((4 / 27 : ℝ) * ‖dyn c q‖⁻¹) * Δ ≤ ‖deriv g y‖ * Δ := by linarith
    exact le_of_mul_le_mul_right h2 hΔ
  have hfinal : ‖deriv ((quad w)^[q]) (g y)‖ ≤ (27 / 4 : ℝ) * (1 + 2 * α) * ‖dyn c q‖ := by
    have h1 : ‖deriv ((quad w)^[q]) (g y)‖ * ((4 / 27 : ℝ) * ‖dyn c q‖⁻¹) ≤ 1 + 2 * α :=
      calc ‖deriv ((quad w)^[q]) (g y)‖ * ((4 / 27 : ℝ) * ‖dyn c q‖⁻¹)
          ≤ ‖deriv ((quad w)^[q]) (g y)‖ * ‖deriv g y‖ :=
            mul_le_mul_of_nonneg_left hdg_low (norm_nonneg _)
        _ ≤ 1 + 2 * α := hprod_le
    have hpos_f : 0 < (4 / 27 : ℝ) * ‖dyn c q‖⁻¹ := by positivity
    have h2 := (le_div_iff₀ hpos_f).mpr h1
    have hsimp : (1 + 2 * α) / ((4 / 27 : ℝ) * ‖dyn c q‖⁻¹) =
        (27 / 4 : ℝ) * (1 + 2 * α) * ‖dyn c q‖ := by
      field_simp [hdyn_pos.ne']
    linarith
  nlinarith

/-- Unconditional single-parameter inverse-branch zero-area criterion for `InfiniteReturns`
(directly targeting `goal:c54b1e8f`): eliminates the parameter-family of inverse branches
`g_w` and `C_d` from `infiniteReturns_inverse_branch_null`, requiring only a single
univalent inverse branch `g` of `(quad c)^[q]` at `c` itself plus a uniform
perturbation bound `‖(quad w)^[q] (g y) - y‖ ≤ α * Δ` on `closedBall c R`. -/
public theorem infiniteReturns_single_inverse_branch_perturb_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C₀ α K : ℝ, 1 ≤ C₀ ∧ 0 ≤ α ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
          0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
          let M_d : ℝ := 7 * (1 + 2 * α) * ‖dyn c q‖
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧
          1 / 48 ≤ Δ * ‖dyn c q‖ ∧
          K ≤ 3 * Δ * ‖deriv (critical q) c‖ ∧
          AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
          InjOn g (ball (critical q c) Δ) ∧
          g (critical q c) = c ∧
          (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y) ∧
          (∀ w ∈ closedBall c R, ∀ y ∈ ball (critical q c) Δ,
            ‖(quad w)^[q] (g y) - y‖ ≤ α * Δ) ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * (1 + 2 * α)) ∧
          (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_postcritical_value_null
  obtain ⟨hinf, C₀, α, K, hC₀, hα, hK, hex⟩ := h
  refine And.intro hinf ⟨C₀, K, hC₀, hK, fun δ hδ ↦ ?_⟩
  obtain ⟨q, Δ, g, hΔ, hL, hRδ, hsz1, hsz2, hga, hginj, hg0, hinv, hpert, hprod, hval⟩ := hex δ hδ
  have hdyn_c : dyn c q ≠ 0 := hinf.nonzero q
  have hdyn_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr hdyn_c
  have hLpos : 0 < ‖deriv (critical q) c‖ := norm_pos_iff.mpr hL
  have h1a : 1 ≤ 1 + 2 * α := by linarith
  let M_d : ℝ := 7 * (1 + 2 * α) * ‖dyn c q‖
  have hM_pos : 0 < M_d := by positivity
  let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
  refine ⟨q, M_d, hM_pos, hL, hRδ, ?_, ?_, hval⟩
  · intro w hw
    have hwc : dist w c ≤ R := mem_closedBall.mp hw
    have hterm1 : 1 / (16 * M_d ^ 2) < Δ / (16 * ‖dyn c q‖) := by
      have hMsq : 49 * ‖dyn c q‖ ^ 2 ≤ M_d ^ 2 := by
        dsimp only [M_d]
        have : 7 * ‖dyn c q‖ ≤ 7 * (1 + 2 * α) * ‖dyn c q‖ := by nlinarith
        nlinarith
      have h1 : 1 / (16 * M_d ^ 2) ≤ 1 / (784 * ‖dyn c q‖ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h2 : 1 / (784 * ‖dyn c q‖ ^ 2) < 1 / (768 * ‖dyn c q‖ ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h3 : 1 / (768 * ‖dyn c q‖ ^ 2) ≤ Δ / (16 * ‖dyn c q‖) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hterm2 : R < Δ / (16 * ‖dyn c q‖) := by
      dsimp only [R, M_d]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : K * (16 * ‖dyn c q‖) ≤ 48 * Δ * ‖deriv (critical q) c‖ * ‖dyn c q‖ := by
        nlinarith
      have h2 : 48 * Δ * ‖deriv (critical q) c‖ * ‖dyn c q‖ <
          Δ * (8 * (7 * (1 + 2 * α) * ‖dyn c q‖) * ‖deriv (critical q) c‖) := by
        have hpos : 0 < Δ * ‖dyn c q‖ * ‖deriv (critical q) c‖ := by positivity
        nlinarith
      linarith
    have hsum : Δ / (16 * ‖dyn c q‖) + Δ / (16 * ‖dyn c q‖) = Δ / (8 * ‖dyn c q‖) := by ring
    have hrad : dist w c + 1 / (16 * M_d ^ 2) < Δ / (8 * ‖dyn c q‖) := by linarith
    exact postcritical_bound_of_single_inverse_branch_perturb hΔ hα hdyn_c le_rfl hrad
      hga hginj hg0 hinv (hpert w hw)
  · have hmul : ‖critical q c‖ * M_d =
        (7 * (1 + 2 * α)) * (‖critical q c‖ * ‖dyn c q‖) := by
      dsimp only [M_d]; ring
    rw [hmul]
    have h1 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 7 * (1 + 2 * α) by positivity)
    have h2 : (7 * (1 + 2 * α)) * (K / (224 * (1 + 2 * α))) = K / 32 := by
      have hne : 1 + 2 * α ≠ 0 := by linarith
      field_simp [hne]
      ring
    linarith

/-- Parameter-derivative single-branch zero-area criterion for `InfiniteReturns`:
replaces the perturbation hypothesis `‖(quad w)^[q] (g y) - y‖ ≤ α * Δ` via the
complex Mean Value Theorem with a parameter-derivative comparability bound
`‖deriv (fun t ↦ (quad t)^[q] (g y)) w‖ ≤ C_p * ‖deriv (critical q) c‖`. -/
public theorem infiniteReturns_single_inverse_branch_param_deriv_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C₀ C_p K : ℝ, 1 ≤ C₀ ∧ 1 ≤ C_p ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
          0 < Δ ∧ deriv (critical q) c ≠ 0 ∧
          let α : ℝ := C_p * K
          let M_d : ℝ := 7 * (1 + 2 * α) * ‖dyn c q‖
          let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
          R ≤ δ ∧
          1 / 48 ≤ Δ * ‖dyn c q‖ ∧
          K ≤ 3 * Δ * ‖deriv (critical q) c‖ ∧
          AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
          InjOn g (ball (critical q c) Δ) ∧
          g (critical q c) = c ∧
          (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y) ∧
          (∀ w ∈ closedBall c R, ∀ y ∈ ball (critical q c) Δ,
            ‖deriv (fun t : ℂ ↦ (quad t)^[q] (g y)) w‖ ≤ C_p * ‖deriv (critical q) c‖) ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / (224 * (1 + 2 * α)) ∧
          (∀ w ∈ closedBall c ((8 * C₀ + 2) * R),
            ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * ((8 * C₀ + 2) * R))} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_single_inverse_branch_perturb_null
  obtain ⟨hinf, C₀, C_p, K, hC₀, hCp, hK, hex⟩ := h
  let α : ℝ := C_p * K
  have hα : 0 ≤ α := by positivity
  refine And.intro hinf ⟨C₀, α, K, hC₀, hα, hK, fun δ hδ ↦ ?_⟩
  obtain ⟨q, Δ, g, hΔ, hL, hRδ, hsz1, hsz2, hga, hginj, hg0, hinv, hpd, hprod, hval⟩ := hex δ hδ
  have hdyn_c : dyn c q ≠ 0 := hinf.nonzero q
  have hdyn_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr hdyn_c
  have hLpos : 0 < ‖deriv (critical q) c‖ := norm_pos_iff.mpr hL
  let M_d : ℝ := 7 * (1 + 2 * α) * ‖dyn c q‖
  have hM_pos : 0 < M_d := by positivity
  let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
  have hR_pos : 0 < R := by positivity
  refine ⟨q, Δ, g, hΔ, hL, hRδ, hsz1, hsz2, hga, hginj, hg0, hinv, ?_, hprod, hval⟩
  intro w hw y hy
  have hdiff : Differentiable ℂ (fun t : ℂ ↦ (quad t)^[q] (g y)) :=
    quad_iterate_differentiable_param (g y) q
  have hmvt : ‖(quad w)^[q] (g y) - (quad c)^[q] (g y)‖ ≤
      (C_p * ‖deriv (critical q) c‖) * ‖w - c‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hdiff u)
      (fun u hu ↦ hpd u hu y hy) (convex_closedBall c R) (mem_closedBall_self hR_pos.le) hw
  rw [hinv y hy] at hmvt
  have hwc : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
  have h1 : (C_p * ‖deriv (critical q) c‖) * ‖w - c‖ ≤ (C_p * ‖deriv (critical q) c‖) * R :=
    mul_le_mul_of_nonneg_left hwc (by positivity)
  have h2 : (C_p * ‖deriv (critical q) c‖) * R = α / (56 * (1 + 2 * α) * ‖dyn c q‖) := by
    dsimp only [R, M_d, α]
    field_simp [hLpos.ne', hdyn_pos.ne']
    ring
  have h3 : α / (56 * (1 + 2 * α) * ‖dyn c q‖) ≤ α * Δ := by
    rw [div_le_iff₀ (by positivity)]
    have h48 : 1 ≤ 48 * (Δ * ‖dyn c q‖) := by linarith
    have h56 : 48 ≤ 56 * (1 + 2 * α) := by linarith
    have hprod_ge : 1 ≤ 56 * (1 + 2 * α) * (Δ * ‖dyn c q‖) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hprod_ge hα
    nlinarith
  linarith

end
end MandelbrotArea.Periods
