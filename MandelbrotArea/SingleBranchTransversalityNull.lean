module

public import MandelbrotArea.SingleBranchPerturbNull
public import MandelbrotArea.Translation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pure single-parameter transversality zero-area criterion for `InfiniteReturns`

Using the intermediate univalent charts
`T k x := (quad c)^[k] (g (critical q c + Δ * x))` on `disk = ball 0 1` and
`Renorm.chart_shift_dist`, we track perturbed orbits `(quad w)^[i] (g y)` and
`(quad w)^[i] w` inductively across all `i ≤ q` in terms of the single-parameter
dynamical weight `Renorm.weights c q = ∑ i ∈ range (q + 1), ‖dyn c i‖⁻¹`.

This completely eliminates every `w`-quantified hypothesis (`hpert`, `hpd`, `hval`)
and auxiliary constants (`C₀`, `C_p`, `α`) from
`infiniteReturns_single_inverse_branch_perturb_null`, reducing planar measure zero
to purely single-parameter data at `c` itself:
- `single_branch_iterated_shift`: uniform perturbation bound for `(quad w)^[q] (g y) - y`.
- `single_branch_critical_shift`: uniform parameter Lipschitz bound for
  `critical q w - critical q c`.
- `infiniteReturns_single_branch_transversality_null`: unconditional `w`-free
  zero-area criterion on `InfiniteReturns` from a single univalent inverse branch `g`
  and single-parameter transversality `‖dyn c q‖ * weights c q ≤ C_T * ‖deriv (critical q) c‖`.
- `infiniteReturns_charts_transversality_null`: direct corollary for `Renorm.Charts`.
- `infiniteReturns_summable_single_branch_null`: corollary for summable dynamical
  weights with non-vanishing Thurston–Levin–Lyubich series
  `1 + ∑' k, (dyn c (k + 1))⁻¹ ≠ 0`.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real BigOperators

namespace MandelbrotArea.Periods
noncomputable section

open Renorm

private lemma critical_eq_iterate' (q : ℕ) (w : ℂ) : critical q w = (quad w)^[q] w :=
  critical_eq q w

private lemma deriv_quad_iterate_at_c (c : ℂ) (k : ℕ) :
    deriv ((quad c)^[k]) c = dyn c k := by
  rw [(state c c k).2.deriv, dyn]

/-- Intermediate normalized univalent chart along a single inverse branch `g`
of `(quad c)^[q]` on `ball (critical q c) Δ`. -/
private def branchTrack (c : ℂ) (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  (quad c)^[k] (g (critical q c + (Δ : ℂ) * x))

private lemma branchTrack_analytic {c : ℂ} {q : ℕ} {Δ : ℝ} {g : ℂ → ℂ}
    (hΔ : 0 < Δ) (hga : AnalyticOnNhd ℂ g (ball (critical q c) Δ)) (k : ℕ) :
    AnalyticOnNhd ℂ (branchTrack c q Δ g k) disk := by
  intro x hx
  have hlin : AnalyticAt ℂ (fun z : ℂ ↦ critical q c + (Δ : ℂ) * z) x := by fun_prop
  have hmap : critical q c + (Δ : ℂ) * x ∈ ball (critical q c) Δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hΔ.le]
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    nlinarith
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ g (critical q c + (Δ : ℂ) * z)) x :=
    AnalyticAt.comp (g := g) (f := fun z : ℂ ↦ critical q c + (Δ : ℂ) * z) (hga _ hmap) hlin
  exact (iterate_entire c k _ (mem_univ _)).comp hg

private lemma branchTrack_inj {c : ℂ} {q k : ℕ} {Δ : ℝ} {g : ℂ → ℂ}
    (hΔ : 0 < Δ) (hk : k ≤ q)
    (hinv : ∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y) :
    InjOn (branchTrack c q Δ g k) disk := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hmap : ∀ x ∈ disk, critical q c + (Δ : ℂ) * x ∈ ball (critical q c) Δ := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hΔ.le]
    nlinarith [mem_ball_zero_iff.mp hx]
  have happly := congrArg ((quad c)^[q - k]) heq
  dsimp only [branchTrack] at happly
  rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel hk,
    hinv _ (hmap x₁ hx₁), hinv _ (hmap x₂ hx₂)] at happly
  have hmul : (Δ : ℂ) * x₁ = (Δ : ℂ) * x₂ := add_left_cancel happly
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hΔ.ne') hmul

private lemma branchTrack_deriv_zero {c : ℂ} {q : ℕ} {Δ : ℝ} {g : ℂ → ℂ}
    (hΔ : 0 < Δ) (hdyn : dyn c q ≠ 0)
    (hga : AnalyticOnNhd ℂ g (ball (critical q c) Δ))
    (hg0 : g (critical q c) = c)
    (hinv : ∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y) (k : ℕ) :
    ‖deriv (branchTrack c q Δ g k) 0‖ = Δ * ‖dyn c k‖ / ‖dyn c q‖ := by
  have hdg_mul : dyn c q * deriv g (critical q c) = 1 := by
    have hev : ((quad c)^[q] ∘ g) =ᶠ[𝓝 (critical q c)] id := by
      filter_upwards [ball_mem_nhds (critical q c) hΔ] with y hy
      exact hinv y hy
    have hd := hev.deriv_eq
    rw [deriv_comp _ (iterate_entire c q _ (mem_univ _)).differentiableAt
      (hga _ (mem_ball_self hΔ)).differentiableAt, hg0, deriv_quad_iterate_at_c, deriv_id'] at hd
    exact hd
  have hdg_norm : ‖deriv g (critical q c)‖ = ‖dyn c q‖⁻¹ := by
    have h1 := congrArg norm hdg_mul
    rw [norm_mul, norm_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hlin : HasDerivAt (fun z : ℂ ↦ critical q c + (Δ : ℂ) * z) (Δ : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Δ : ℂ)).const_add (critical q c)
  have hga0 : HasDerivAt g (deriv g (critical q c)) (critical q c + (Δ : ℂ) * 0) := by
    simpa using (hga _ (mem_ball_self hΔ)).differentiableAt.hasDerivAt
  have hgcomp : HasDerivAt (fun z : ℂ ↦ g (critical q c + (Δ : ℂ) * z))
      (deriv g (critical q c) * (Δ : ℂ)) 0 := hga0.comp 0 hlin
  have hiter : HasDerivAt ((quad c)^[k]) (dyn c k) (g (critical q c + (Δ : ℂ) * 0)) := by
    have h := (iterate_entire c k c (mem_univ _)).differentiableAt.hasDerivAt
    rw [deriv_quad_iterate_at_c] at h
    simpa [hg0] using h
  have htot : HasDerivAt (branchTrack c q Δ g k)
      (dyn c k * (deriv g (critical q c) * (Δ : ℂ))) 0 := hiter.comp 0 hgcomp
  rw [htot.deriv, norm_mul, norm_mul, hdg_norm, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
  have hdyn_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr hdyn
  field_simp [hdyn_pos.ne']

/-- Iterated orbit-tracking bound along a single univalent inverse branch `g` of
`(quad c)^[q]` on `ball (critical q c) Δ`: for every `y ∈ ball (critical q c) (Δ / 8)`
and every `w` with `32 * ‖w - c‖ * ‖dyn c q‖ * weights c q ≤ Δ`,
`‖(quad w)^[q] (g y) - y‖ ≤ 4 * ‖dyn c q‖ * (weights c q - 1) * ‖w - c‖`. -/
public theorem single_branch_iterated_shift {c w y : ℂ} {q : ℕ} {Δ : ℝ} {g : ℂ → ℂ}
    (hΔ : 0 < Δ) (hdyn : dyn c q ≠ 0)
    (hga : AnalyticOnNhd ℂ g (ball (critical q c) Δ))
    (hg0 : g (critical q c) = c)
    (hinv : ∀ u ∈ ball (critical q c) Δ, (quad c)^[q] (g u) = u)
    (hy : y ∈ ball (critical q c) (Δ / 8))
    (hw : 32 * ‖w - c‖ * ‖dyn c q‖ * weights c q ≤ Δ) :
    ‖(quad w)^[q] (g y) - y‖ ≤ 4 * ‖dyn c q‖ * (weights c q - 1) * ‖w - c‖ := by
  by_cases hwc : w = c
  · subst hwc
    have hyΔ : y ∈ ball (critical q w) Δ :=
      ball_subset_ball (by linarith) hy
    rw [hinv y hyΔ, sub_self, norm_zero, sub_self, norm_zero, mul_zero]
  have hwc_pos : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
  have hdyn_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr hdyn
  let x₀ : ℂ := (y - critical q c) / (Δ : ℂ)
  have hx₀_norm : ‖x₀‖ < 1 / 8 := by
    dsimp only [x₀]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le, div_lt_iff₀ hΔ]
    have hdist : ‖y - critical q c‖ < Δ / 8 := by
      simpa [mem_ball, dist_eq_norm] using hy
    linarith
  have hx₀_eq : critical q c + (Δ : ℂ) * x₀ = y := by
    dsimp only [x₀]
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    field_simp [hΔc]
    ring
  have hstep_ind : ∀ i ≤ q, ∃ x : ℂ,
      ‖x - x₀‖ ≤ 4 * ‖w - c‖ * ‖dyn c q‖ * (weights c i - 1) / Δ ∧
      branchTrack c q Δ g i x = (quad w)^[i] (g y) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨x₀, ?_, ?_⟩
      · rw [sub_self, norm_zero, weights_zero, sub_self, mul_zero, zero_div]
      · simp [branchTrack, hx₀_eq]
    | succ i ih =>
      obtain ⟨x, hx_dist, hx_eq⟩ := ih (Nat.le_of_succ_le hi)
      have hdyn_i : dyn c (i + 1) ≠ 0 := Return.dyn_before hdyn hi
      have hdyn_i_pos : 0 < ‖dyn c (i + 1)‖ := norm_pos_iff.mpr hdyn_i
      let s : ℝ := 4 * ‖w - c‖ * ‖dyn c q‖ / (Δ * ‖dyn c (i + 1)‖)
      have hs_pos : 0 < s := by positivity
      have hx_norm_le : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀ |>.trans_eq (add_comm _ _)
      have hweights_le : weights c (i + 1) ≤ weights c q := weights_mono c hi
      have hsum_s : ‖x - x₀‖ + s ≤ 4 * ‖w - c‖ * ‖dyn c q‖ * (weights c (i + 1) - 1) / Δ := by
        have hstep_eq :
            4 * ‖w - c‖ * ‖dyn c q‖ * (weights c i - 1) / Δ + s =
            4 * ‖w - c‖ * ‖dyn c q‖ * (weights c (i + 1) - 1) / Δ := by
          dsimp only [s]
          rw [weights_step]
          field_simp [hΔ.ne', hdyn_i_pos.ne']
          ring
        linarith
      have htotal_le : 4 * ‖w - c‖ * ‖dyn c q‖ * (weights c (i + 1) - 1) / Δ ≤ 1 / 8 := by
        rw [div_le_iff₀ hΔ]
        have h1 : weights c (i + 1) - 1 ≤ weights c q := by linarith
        have h2 : 4 * ‖w - c‖ * ‖dyn c q‖ * (weights c (i + 1) - 1) ≤
            4 * ‖w - c‖ * ‖dyn c q‖ * weights c q :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      have hxs_le : ‖x‖ + s ≤ 1 / 4 := by linarith
      have hsmall : 3 * ‖w - c‖ < s * ‖deriv (branchTrack c q Δ g (i + 1)) 0‖ := by
        rw [branchTrack_deriv_zero hΔ hdyn hga hg0 hinv (i + 1)]
        dsimp only [s]
        have hsimp :
            (4 * ‖w - c‖ * ‖dyn c q‖ / (Δ * ‖dyn c (i + 1)‖)) *
              (Δ * ‖dyn c (i + 1)‖ / ‖dyn c q‖) = 4 * ‖w - c‖ := by
          field_simp [hΔ.ne', hdyn_pos.ne', hdyn_i_pos.ne']
        rw [hsimp]
        linarith
      obtain ⟨x', hx'_dist, hx'_eq⟩ := chart_shift_dist
        (branchTrack_analytic hΔ hga (i + 1))
        (branchTrack_inj hΔ hi hinv)
        hs_pos.le hxs_le hsmall
      refine ⟨x', ?_, ?_⟩
      · have htri : ‖x' - x₀‖ ≤ ‖x' - x‖ + ‖x - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x' - x) (x - x₀)
        linarith
      · rw [hx'_eq]
        have htr : branchTrack c q Δ g (i + 1) x = quad c (branchTrack c q Δ g i x) := by
          simp [branchTrack, iterate_succ_apply']
        rw [htr, hx_eq, iterate_succ_apply', quad, quad]
        ring
  obtain ⟨xq, hxq_dist, hxq_eq⟩ := hstep_ind q le_rfl
  have hxq_in : xq ∈ disk := by
    change xq ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    have h1 : ‖xq‖ ≤ ‖x₀‖ + ‖xq - x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (xq - x₀) x₀ |>.trans_eq (add_comm _ _)
    have h2 : 4 * ‖w - c‖ * ‖dyn c q‖ * (weights c q - 1) / Δ ≤ 1 / 8 := by
      rw [div_le_iff₀ hΔ]
      have hw1 : weights c q - 1 ≤ weights c q := by linarith
      have hm := mul_le_mul_of_nonneg_left hw1 (show 0 ≤ 4 * ‖w - c‖ * ‖dyn c q‖ by positivity)
      linarith
    linarith
  have hTq : branchTrack c q Δ g q xq = critical q c + (Δ : ℂ) * xq := by
    dsimp only [branchTrack]
    apply hinv
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hΔ.le]
    nlinarith [mem_ball_zero_iff.mp hxq_in]
  have hdiff : (quad w)^[q] (g y) - y = (Δ : ℂ) * (xq - x₀) := by
    rw [← hxq_eq, hTq, ← hx₀_eq]
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
  have hm := mul_le_mul_of_nonneg_left hxq_dist hΔ.le
  have hsimp : Δ * (4 * ‖w - c‖ * ‖dyn c q‖ * (weights c q - 1) / Δ) =
      4 * ‖dyn c q‖ * (weights c q - 1) * ‖w - c‖ := by
    field_simp [hΔ.ne']
  linarith

/-- Parameter Lipschitz bound for `critical q w - critical q c` along a single
univalent inverse branch `g` of `(quad c)^[q]` on `ball (critical q c) Δ`:
for every `w` with `16 * ‖w - c‖ * ‖dyn c q‖ * weights c q ≤ Δ`,
`‖critical q w - critical q c‖ ≤ 4 * ‖dyn c q‖ * weights c q * ‖w - c‖`. -/
public theorem single_branch_critical_shift {c w : ℂ} {q : ℕ} {Δ : ℝ} {g : ℂ → ℂ}
    (hΔ : 0 < Δ) (hdyn : dyn c q ≠ 0)
    (hga : AnalyticOnNhd ℂ g (ball (critical q c) Δ))
    (hg0 : g (critical q c) = c)
    (hinv : ∀ u ∈ ball (critical q c) Δ, (quad c)^[q] (g u) = u)
    (hw : 16 * ‖w - c‖ * ‖dyn c q‖ * weights c q ≤ Δ) :
    ‖critical q w - critical q c‖ ≤ 4 * ‖dyn c q‖ * weights c q * ‖w - c‖ := by
  by_cases hwc : w = c
  · subst hwc
    simp
  have hwc_pos : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
  have hdyn_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr hdyn
  have hstep_ind : ∀ i ≤ q, ∃ x : ℂ,
      ‖x‖ ≤ 4 * ‖w - c‖ * ‖dyn c q‖ * weights c i / Δ ∧
      branchTrack c q Δ g i x = (quad w)^[i] w := by
    intro i hi
    induction i with
    | zero =>
      let s₀ : ℝ := 4 * ‖w - c‖ * ‖dyn c q‖ / Δ
      have hs₀_pos : 0 < s₀ := by positivity
      have hs₀_le : ‖(0 : ℂ)‖ + s₀ ≤ 1 / 4 := by
        rw [norm_zero, zero_add]
        dsimp only [s₀]
        rw [div_le_iff₀ hΔ]
        have hw1 : 1 ≤ weights c q := weights_one c q
        have hm := mul_le_mul_of_nonneg_left hw1 (show 0 ≤ 16 * ‖w - c‖ * ‖dyn c q‖ by positivity)
        linarith
      have hsmall₀ : 3 * ‖w - c‖ < s₀ * ‖deriv (branchTrack c q Δ g 0) 0‖ := by
        rw [branchTrack_deriv_zero hΔ hdyn hga hg0 hinv 0]
        have hd0 : ‖dyn c 0‖ = 1 := by simp [dyn, orbit]
        rw [hd0, mul_one]
        dsimp only [s₀]
        have hsimp : (4 * ‖w - c‖ * ‖dyn c q‖ / Δ) * (Δ / ‖dyn c q‖) = 4 * ‖w - c‖ := by
          field_simp [hΔ.ne', hdyn_pos.ne']
        rw [hsimp]
        linarith
      obtain ⟨x₀, hx₀_dist, hx₀_eq⟩ := chart_shift_dist
        (branchTrack_analytic hΔ hga 0)
        (branchTrack_inj hΔ (Nat.zero_le q) hinv)
        hs₀_pos.le hs₀_le hsmall₀
      refine ⟨x₀, ?_, ?_⟩
      · rw [weights_zero, mul_one]
        simpa [s₀] using hx₀_dist
      · rw [hx₀_eq]
        simp [branchTrack, hg0]
    | succ i ih =>
      obtain ⟨x, hx_norm, hx_eq⟩ := ih (Nat.le_of_succ_le hi)
      have hdyn_i : dyn c (i + 1) ≠ 0 := Return.dyn_before hdyn hi
      have hdyn_i_pos : 0 < ‖dyn c (i + 1)‖ := norm_pos_iff.mpr hdyn_i
      let s : ℝ := 4 * ‖w - c‖ * ‖dyn c q‖ / (Δ * ‖dyn c (i + 1)‖)
      have hs_pos : 0 < s := by positivity
      have hsum_s : ‖x‖ + s ≤ 4 * ‖w - c‖ * ‖dyn c q‖ * weights c (i + 1) / Δ := by
        have hstep_eq :
            4 * ‖w - c‖ * ‖dyn c q‖ * weights c i / Δ + s =
            4 * ‖w - c‖ * ‖dyn c q‖ * weights c (i + 1) / Δ := by
          dsimp only [s]
          rw [weights_step]
          field_simp [hΔ.ne', hdyn_i_pos.ne']
        linarith
      have hxs_le : ‖x‖ + s ≤ 1 / 4 := by
        have htotal : 4 * ‖w - c‖ * ‖dyn c q‖ * weights c (i + 1) / Δ ≤ 1 / 4 := by
          rw [div_le_iff₀ hΔ]
          have hwm := weights_mono c hi
          have hm := mul_le_mul_of_nonneg_left hwm (show 0 ≤ 4 * ‖w - c‖ * ‖dyn c q‖ by positivity)
          linarith
        linarith
      have hsmall : 3 * ‖w - c‖ < s * ‖deriv (branchTrack c q Δ g (i + 1)) 0‖ := by
        rw [branchTrack_deriv_zero hΔ hdyn hga hg0 hinv (i + 1)]
        dsimp only [s]
        have hsimp :
            (4 * ‖w - c‖ * ‖dyn c q‖ / (Δ * ‖dyn c (i + 1)‖)) *
              (Δ * ‖dyn c (i + 1)‖ / ‖dyn c q‖) = 4 * ‖w - c‖ := by
          field_simp [hΔ.ne', hdyn_pos.ne', hdyn_i_pos.ne']
        rw [hsimp]
        linarith
      obtain ⟨x', hx'_dist, hx'_eq⟩ := chart_shift_dist
        (branchTrack_analytic hΔ hga (i + 1))
        (branchTrack_inj hΔ hi hinv)
        hs_pos.le hxs_le hsmall
      refine ⟨x', ?_, ?_⟩
      · have htri : ‖x'‖ ≤ ‖x' - x‖ + ‖x‖ := by
          simpa [sub_add_cancel] using norm_add_le (x' - x) x
        linarith
      · rw [hx'_eq]
        have htr : branchTrack c q Δ g (i + 1) x = quad c (branchTrack c q Δ g i x) := by
          simp [branchTrack, iterate_succ_apply']
        rw [htr, hx_eq, iterate_succ_apply', quad, quad]
        ring
  obtain ⟨xq, hxq_norm, hxq_eq⟩ := hstep_ind q le_rfl
  have hxq_in : xq ∈ disk := by
    change xq ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    have h1 : 4 * ‖w - c‖ * ‖dyn c q‖ * weights c q / Δ ≤ 1 / 4 := by
      rw [div_le_iff₀ hΔ]
      linarith
    linarith
  have hTq : branchTrack c q Δ g q xq = critical q c + (Δ : ℂ) * xq := by
    dsimp only [branchTrack]
    apply hinv
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hΔ.le]
    nlinarith [mem_ball_zero_iff.mp hxq_in]
  have hdiff : critical q w - critical q c = (Δ : ℂ) * xq := by
    rw [critical_eq_iterate', ← hxq_eq, hTq]
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
  have hm := mul_le_mul_of_nonneg_left hxq_norm hΔ.le
  have hsimp : Δ * (4 * ‖w - c‖ * ‖dyn c q‖ * weights c q / Δ) =
      4 * ‖dyn c q‖ * weights c q * ‖w - c‖ := by
    field_simp [hΔ.ne']
  linarith

/-- Purely single-parameter zero-area criterion for `InfiniteReturns`
(directly targeting `goal:c54b1e8f`): eliminates all `w`-family perturbation,
parameter-derivative, and value-bound hypotheses from
`infiniteReturns_single_inverse_branch_perturb_null` using `single_branch_iterated_shift`
and `single_branch_critical_shift`. Only a single univalent inverse branch `g` at `c`,
conformal scale `4 * C_T ^ 2 * K ≤ Δ * ‖dyn c q‖`, close return
`‖critical q c‖ * ‖dyn c q‖ ≤ K / 672`, and single-parameter transversality
`‖dyn c q‖ * weights c q ≤ C_T * ‖deriv (critical q) c‖` are needed. -/
public theorem infiniteReturns_single_branch_transversality_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C_T K : ℝ, 1 ≤ C_T ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
          0 < Δ ∧
          K / (168 * ‖dyn c q‖ * ‖deriv (critical q) c‖) ≤ δ ∧
          4 * C_T ^ 2 * K ≤ Δ * ‖dyn c q‖ ∧
          ‖dyn c q‖ * weights c q ≤ C_T * ‖deriv (critical q) c‖ ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / 672 ∧
          AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
          InjOn g (ball (critical q c) Δ) ∧
          g (critical q c) = c ∧
          (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y)} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_single_inverse_branch_perturb_null
  obtain ⟨hinf, C_T, K, hCT, hK, hex⟩ := h
  let C₀ : ℝ := 4 * C_T + 1
  have hC₀ : 1 ≤ C₀ := by dsimp only [C₀]; linarith
  refine And.intro hinf ⟨C₀, 1, K, hC₀, zero_le_one, hK, fun δ hδ ↦ ?_⟩
  obtain ⟨q, Δ, g, hΔ, hRδ, hscale, htrans, hprod, hga, hginj, hg0, hinv⟩ := hex δ hδ
  have hdyn_c : dyn c q ≠ 0 := hinf.nonzero q
  have hdyn_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr hdyn_c
  have hw1 : 1 ≤ weights c q := weights_one c q
  have hLpos : 0 < ‖deriv (critical q) c‖ := by
    have h1 : 0 < ‖dyn c q‖ * weights c q := by positivity
    have h2 : 0 < C_T * ‖deriv (critical q) c‖ := h1.trans_le htrans
    exact pos_of_mul_pos_right h2 (by linarith)
  have hL : deriv (critical q) c ≠ 0 := norm_pos_iff.mp hLpos
  let Δ' : ℝ := Δ / 8
  have hΔ' : 0 < Δ' := by positivity
  have hsub : ball (critical q c) Δ' ⊆ ball (critical q c) Δ :=
    ball_subset_ball (by dsimp only [Δ']; linarith)
  let M_d : ℝ := 7 * (1 + 2 * (1 : ℝ)) * ‖dyn c q‖
  let R : ℝ := K / (8 * M_d * ‖deriv (critical q) c‖)
  have hR_eq : R = K / (168 * ‖dyn c q‖ * ‖deriv (critical q) c‖) := by
    dsimp only [R, M_d]
    ring
  refine ⟨q, Δ', g, hΔ', hL, ?_, ?_, ?_, hga.mono hsub, hginj.mono hsub, hg0,
    fun y hy ↦ hinv y (hsub hy), ?_, ?_, ?_⟩
  · simpa only [← hR_eq] using hRδ
  · dsimp only [Δ']
    have hCT2 : 1 ≤ C_T ^ 2 := by nlinarith
    have h4 : 4 ≤ 4 * C_T ^ 2 * K := by nlinarith
    linarith
  · dsimp only [Δ']
    have hdyn_le : ‖dyn c q‖ ≤ C_T * ‖deriv (critical q) c‖ := by
      have : ‖dyn c q‖ ≤ ‖dyn c q‖ * weights c q := by nlinarith
      linarith
    have h1 : 4 * C_T ^ 2 * K ≤ Δ * (C_T * ‖deriv (critical q) c‖) :=
      hscale.trans (mul_le_mul_of_nonneg_left hdyn_le hΔ.le)
    have h2 : 4 * C_T * K ≤ Δ * ‖deriv (critical q) c‖ := by
      nlinarith
    nlinarith
  · intro w hw y hy
    have hwc : ‖w - c‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hw
    have hcond : 32 * ‖w - c‖ * ‖dyn c q‖ * weights c q ≤ Δ := by
      have h1 : 32 * ‖w - c‖ * ‖dyn c q‖ * weights c q ≤
          32 * R * (C_T * ‖deriv (critical q) c‖) := by
        have hstep1 : 32 * ‖w - c‖ * ‖dyn c q‖ * weights c q =
            32 * ‖w - c‖ * (‖dyn c q‖ * weights c q) := by ring
        rw [hstep1]
        have ha : 32 * ‖w - c‖ ≤ 32 * R := by linarith
        exact mul_le_mul ha htrans (by positivity) (by positivity)
      have h2 : 32 * R * (C_T * ‖deriv (critical q) c‖) =
          (32 / 168 : ℝ) * C_T * K / ‖dyn c q‖ := by
        rw [hR_eq]
        field_simp [hdyn_pos.ne', hLpos.ne']
      have h3 : (32 / 168 : ℝ) * C_T * K / ‖dyn c q‖ ≤ Δ := by
        rw [div_le_iff₀ hdyn_pos]
        have hCT2 : C_T ≤ C_T ^ 2 := by nlinarith
        nlinarith
      linarith
    have hshift := single_branch_iterated_shift hΔ hdyn_c hga hg0 hinv hy hcond
    have hle1 : weights c q - 1 ≤ weights c q := by linarith
    have hle2 : 4 * ‖dyn c q‖ * (weights c q - 1) * ‖w - c‖ ≤
        4 * ‖dyn c q‖ * weights c q * ‖w - c‖ := by
      have h1 := mul_le_mul_of_nonneg_left hle1 (show 0 ≤ 4 * ‖dyn c q‖ by positivity)
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hle3 : 4 * ‖dyn c q‖ * weights c q * ‖w - c‖ ≤ 1 * Δ' := by
      dsimp only [Δ']
      linarith
    linarith
  · convert hprod using 2
    norm_num
  · intro w hw
    let r : ℝ := (8 * C₀ + 2) * R
    have hwc : ‖w - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm, r] using hw
    have hr_pos : 0 < r := by
      dsimp only [r, C₀]
      rw [hR_eq]
      positivity
    have hcond : 16 * ‖w - c‖ * ‖dyn c q‖ * weights c q ≤ Δ := by
      have h1 : 16 * ‖w - c‖ * ‖dyn c q‖ * weights c q ≤
          16 * r * (C_T * ‖deriv (critical q) c‖) := by
        have hstep1 : 16 * ‖w - c‖ * ‖dyn c q‖ * weights c q =
            16 * ‖w - c‖ * (‖dyn c q‖ * weights c q) := by ring
        rw [hstep1]
        have ha : 16 * ‖w - c‖ ≤ 16 * r := by linarith
        exact mul_le_mul ha htrans (by positivity) (by positivity)
      have h2 : 16 * r * (C_T * ‖deriv (critical q) c‖) =
          16 * (32 * C_T + 10) * C_T * K / (168 * ‖dyn c q‖) := by
        dsimp only [r, C₀]
        rw [hR_eq]
        field_simp [hdyn_pos.ne', hLpos.ne']
        ring
      have h3 : 16 * (32 * C_T + 10) * C_T * K / (168 * ‖dyn c q‖) ≤ Δ := by
        rw [div_le_iff₀ (by positivity)]
        have h42 : 32 * C_T + 10 ≤ 42 * C_T := by linarith
        have h672 : 16 * (32 * C_T + 10) * C_T ≤ 672 * C_T ^ 2 := by nlinarith
        have hmul : 16 * (32 * C_T + 10) * C_T * K ≤ 672 * C_T ^ 2 * K := by nlinarith
        linarith
      linarith
    have hshift := single_branch_critical_shift hΔ hdyn_c hga hg0 hinv hcond
    have hdiff_le : ‖critical q w - critical q c‖ ≤ 4 * C_T * ‖deriv (critical q) c‖ * r := by
      have h1 : 4 * ‖dyn c q‖ * weights c q * ‖w - c‖ ≤
          4 * (C_T * ‖deriv (critical q) c‖) * r := by
        have hstep1 : 4 * ‖dyn c q‖ * weights c q * ‖w - c‖ =
            4 * (‖dyn c q‖ * weights c q) * ‖w - c‖ := by ring
        rw [hstep1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left htrans (by norm_num)) hwc
          (norm_nonneg _) (by positivity)
      linarith
    have hc_le : ‖critical q c‖ ≤ ‖deriv (critical q) c‖ * r := by
      have h1 : ‖critical q c‖ ≤ K / (672 * ‖dyn c q‖) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : K / (672 * ‖dyn c q‖) = (1 / 4 : ℝ) * ‖deriv (critical q) c‖ * R := by
        rw [hR_eq]
        field_simp [hdyn_pos.ne', hLpos.ne']
        ring
      have hR_pos : 0 < R := by rw [hR_eq]; positivity
      have h3 : (1 / 4 : ℝ) * R ≤ r := by
        dsimp only [r, C₀]
        nlinarith
      have h4 : (1 / 4 : ℝ) * ‖deriv (critical q) c‖ * R ≤ ‖deriv (critical q) c‖ * r := by
        nlinarith
      linarith
    have htri : ‖critical q w‖ ≤ ‖critical q c‖ + ‖critical q w - critical q c‖ := by
      simpa [add_sub_cancel] using norm_add_le (critical q c) (critical q w - critical q c)
    have hsum_eq : ‖deriv (critical q) c‖ * r + 4 * C_T * ‖deriv (critical q) c‖ * r =
        C₀ * ‖deriv (critical q) c‖ * r := by
      dsimp only [C₀]; ring
    change ‖critical q w‖ ≤ C₀ * ‖deriv (critical q) c‖ * r
    linarith

/-- Direct `Renorm.Charts` corollary of `infiniteReturns_single_branch_transversality_null`:
any `Renorm.Charts c q U V φ ψ` yields a univalent inverse branch on
`ball (critical q c) (‖deriv ψ 0‖ / 4)` via the Koebe 1/4 theorem and `tailChart`,
so planar measure zero reduces to conformal target scale `16 * C_T ^ 2 * K ≤ ‖deriv ψ 0‖ * ‖dyn c q‖`,
close return `‖critical q c‖ * ‖dyn c q‖ ≤ K / 672`, and single-parameter transversality. -/
public theorem infiniteReturns_charts_transversality_null :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ C_T K : ℝ, 1 ≤ C_T ∧ 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ (q : ℕ) (U V : Set ℂ) (φ ψ : ℂ → ℂ),
          Charts c q U V φ ψ ∧
          K / (168 * ‖dyn c q‖ * ‖deriv (critical q) c‖) ≤ δ ∧
          16 * C_T ^ 2 * K ≤ ‖deriv ψ 0‖ * ‖dyn c q‖ ∧
          ‖dyn c q‖ * weights c q ≤ C_T * ‖deriv (critical q) c‖ ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / 672} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_single_branch_transversality_null
  obtain ⟨hinf, C_T, K, hCT, hK, hex⟩ := h
  refine And.intro hinf ⟨C_T, K, hCT, hK, fun δ hδ ↦ ?_⟩
  obtain ⟨q, U, V, φ, ψ, hch, hRδ, hscale, htrans, hprod⟩ := hex δ hδ
  have hψ_pos : 0 < ‖deriv ψ 0‖ :=
    norm_pos_iff.mpr (hch.target.bij.injOn.deriv_ne_zero isOpen_ball Charts.center_mem
      (hch.target.analytic _ Charts.center_mem))
  let Δ : ℝ := ‖deriv ψ 0‖ / 4
  have hΔ : 0 < Δ := by positivity
  have hkoebe : ball (critical q c) Δ ⊆ ψ '' disk := by
    rw [← hch.value]
    exact koebe_quarter hch.target.analytic hch.target.bij.injOn
  let g : ℂ → ℂ := tailChart c q U ψ ∘ invFunOn ψ disk
  have hinv_mem : ∀ y ∈ ball (critical q c) Δ,
      invFunOn ψ disk y ∈ disk ∧ ψ (invFunOn ψ disk y) = y := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hkoebe hy
    exact ⟨by simpa [hch.target.bij.injOn.leftInvOn_invFunOn hz] using hz,
      by rw [hch.target.bij.injOn.leftInvOn_invFunOn hz]⟩
  refine ⟨q, Δ, g, hΔ, hRδ, ?_, htrans, hprod, ?_, ?_, ?_, ?_⟩
  · dsimp only [Δ]; linarith
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hkoebe hy
    have hinv_ana : AnalyticAt ℂ (invFunOn ψ disk) (ψ z) :=
      inverse_analytic isOpen_ball hch.target.bij.injOn hz (hch.target.analytic z hz)
    have htail_ana : AnalyticAt ℂ (tailChart c q U ψ) (invFunOn ψ disk (ψ z)) := by
      rw [hch.target.bij.injOn.leftInvOn_invFunOn hz]
      exact hch.tail_analytic z hz
    exact htail_ana.comp hinv_ana
  · intro y₁ hy₁ y₂ hy₂ heq
    obtain ⟨hz₁, hψ₁⟩ := hinv_mem y₁ hy₁
    obtain ⟨hz₂, hψ₂⟩ := hinv_mem y₂ hy₂
    have heq' : invFunOn ψ disk y₁ = invFunOn ψ disk y₂ :=
      hch.tail_inj hz₁ hz₂ heq
    rw [← hψ₁, ← hψ₂, heq']
  · dsimp only [g]
    rw [comp_apply, ← hch.value, hch.target.bij.injOn.leftInvOn_invFunOn Charts.center_mem,
      hch.tail_zero]
  · intro y hy
    obtain ⟨hz, hψ⟩ := hinv_mem y hy
    dsimp only [g]
    rw [comp_apply, hch.tail_equation hz, hψ]

/-- Summable-weights single-branch zero-area criterion for `InfiniteReturns`:
whenever `c` has summable reciprocal dynamical derivatives
`Summable (fun k ↦ ‖(dyn c k)⁻¹‖)` and non-vanishing Thurston–Levin–Lyubich series
`1 + ∑' k : ℕ, (dyn c (k + 1))⁻¹ ≠ 0`, both the scale condition `R ≤ δ` and the
transversality bound `‖dyn c q‖ * weights c q ≤ C_T * ‖deriv (critical q) c‖` hold
automatically for all sufficiently large `q`, so arbitrarily large conformal scale
`B ≤ Δ * ‖dyn c q‖` with close return `‖critical q c‖ * ‖dyn c q‖ ≤ K / 672`
suffices for planar measure zero. -/
public theorem infiniteReturns_summable_single_branch_null :
    volume {c : ℂ | InfiniteReturns c ∧
      Summable (fun k : ℕ ↦ ‖(dyn c k)⁻¹‖) ∧
      (1 : ℂ) + (∑' k : ℕ, (dyn c (k + 1))⁻¹) ≠ 0 ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ (N : ℕ) (B : ℝ),
        ∃ (q : ℕ) (Δ : ℝ) (g : ℂ → ℂ),
          N ≤ q ∧ 0 < Δ ∧
          B ≤ Δ * ‖dyn c q‖ ∧
          ‖critical q c‖ * ‖dyn c q‖ ≤ K / 672 ∧
          AnalyticOnNhd ℂ g (ball (critical q c) Δ) ∧
          InjOn g (ball (critical q c) Δ) ∧
          g (critical q c) = c ∧
          (∀ y ∈ ball (critical q c) Δ, (quad c)^[q] (g y) = y)} = 0 := by
  refine measure_mono_null (fun c h ↦ ?_) infiniteReturns_single_branch_transversality_null
  obtain ⟨hinf, hsum, hLne, K, hK, hex⟩ := h
  let L : ℂ := 1 + ∑' k : ℕ, (dyn c (k + 1))⁻¹
  have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hLne
  let W : ℝ := ∑' k : ℕ, ‖(dyn c k)⁻¹‖
  have hW_ge : ∀ q : ℕ, weights c q ≤ W := fun q ↦ by
    unfold weights
    have h1 : (∑ i ∈ Finset.range (q + 1), ‖dyn c i‖⁻¹) =
        ∑ i ∈ Finset.range (q + 1), ‖(dyn c i)⁻¹‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_inv]
    rw [h1]
    exact hsum.sum_le_tsum (Finset.range (q + 1)) (fun _ _ ↦ norm_nonneg _)
  let C_T : ℝ := max 1 (2 * W / ‖L‖)
  have hCT : 1 ≤ C_T := le_max_left _ _
  have hCT_ge : 2 * W / ‖L‖ ≤ C_T := le_max_right _ _
  have hsum_shift : Summable (fun k : ℕ ↦ (dyn c (k + 1))⁻¹) :=
    (hsum.of_norm).comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  have htend_L : Tendsto (fun q : ℕ ↦ (1 : ℂ) + ∑ k ∈ Finset.range q, (dyn c (k + 1))⁻¹)
      atTop (𝓝 L) :=
    (hsum_shift.hasSum.tendsto_sum_nat).const_add 1
  have htend_norm : Tendsto (fun q : ℕ ↦ ‖(1 : ℂ) + ∑ k ∈ Finset.range q, (dyn c (k + 1))⁻¹‖)
      atTop (𝓝 ‖L‖) := htend_L.norm
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (htend_norm.eventually (Ioi_mem_nhds (half_lt_self hLpos)))
  have htend_inv : Tendsto (fun q : ℕ ↦ ‖(dyn c q)⁻¹‖) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  refine And.intro hinf ⟨C_T, K, hCT, hK, fun δ hδ ↦ ?_⟩
  let ε : ℝ := Real.sqrt (168 * (‖L‖ / 2) * δ / K)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε_pos
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (htend_inv.eventually (Iio_mem_nhds hε_pos))
  obtain ⟨q, Δ, g, hqN, hΔ, hscale, hprod, hga, hginj, hg0, hinv⟩ :=
    hex (max N₁ N₂) (4 * C_T ^ 2 * K)
  have hq1 : N₁ ≤ q := (le_max_left N₁ N₂).trans hqN
  have hq2 : N₂ ≤ q := (le_max_right N₁ N₂).trans hqN
  have hdyn_q : dyn c q ≠ 0 := hinf.nonzero q
  have hdyn_pos : 0 < ‖dyn c q‖ := norm_pos_iff.mpr hdyn_q
  have hdiv_eq : deriv (critical q) c / dyn c q =
      (1 : ℂ) + ∑ k ∈ Finset.range q, (dyn c (k + 1))⁻¹ := by
    have hid := deriv_critical_div_dyn_eq_one_add_sum c q (fun k _ ↦ hinf.nonzero k)
    rw [hid]
    congr 1
    have hbij : Finset.Icc 1 q = (Finset.range q).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        omega
    rw [hbij, Finset.sum_map]
    rfl
  have hratio : ‖L‖ / 2 < ‖deriv (critical q) c‖ / ‖dyn c q‖ := by
    rw [← norm_div, hdiv_eq]
    exact hN₁ q hq1
  have hderiv_lb : (‖L‖ / 2) * ‖dyn c q‖ ≤ ‖deriv (critical q) c‖ := by
    have := (lt_div_iff₀ hdyn_pos).mp hratio
    linarith
  have htrans : ‖dyn c q‖ * weights c q ≤ C_T * ‖deriv (critical q) c‖ := by
    have h1 : ‖dyn c q‖ * weights c q ≤ ‖dyn c q‖ * W :=
      mul_le_mul_of_nonneg_left (hW_ge q) hdyn_pos.le
    have h2 : W ≤ C_T * (‖L‖ / 2) := by
      have := (div_le_iff₀ hLpos).mp hCT_ge
      linarith
    have h3 : ‖dyn c q‖ * W ≤ ‖dyn c q‖ * (C_T * (‖L‖ / 2)) :=
      mul_le_mul_of_nonneg_left h2 hdyn_pos.le
    have h4 : ‖dyn c q‖ * (C_T * (‖L‖ / 2)) = C_T * ((‖L‖ / 2) * ‖dyn c q‖) := by ring
    have h5 : C_T * ((‖L‖ / 2) * ‖dyn c q‖) ≤ C_T * ‖deriv (critical q) c‖ :=
      mul_le_mul_of_nonneg_left hderiv_lb (by linarith)
    linarith
  have hRδ : K / (168 * ‖dyn c q‖ * ‖deriv (critical q) c‖) ≤ δ := by
    have hinv_lt : ‖dyn c q‖⁻¹ < ε := by simpa [norm_inv] using hN₂ q hq2
    have hsq : (‖dyn c q‖⁻¹) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_lt.le 2
    have hε2 : ε ^ 2 = 168 * (‖L‖ / 2) * δ / K := Real.sq_sqrt (by positivity)
    rw [hε2, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)] at hsq
    have hK_le : K ≤ 168 * (‖L‖ / 2) * δ * ‖dyn c q‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ K by positivity)
      have hsimp : K * (168 * (‖L‖ / 2) * δ / K * ‖dyn c q‖ ^ 2) =
          168 * (‖L‖ / 2) * δ * ‖dyn c q‖ ^ 2 := by
        field_simp [(show 0 < K by positivity).ne']
      linarith
    have hd_pos : 0 < ‖deriv (critical q) c‖ := by
      have : 0 < (‖L‖ / 2) * ‖dyn c q‖ := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)]
    have hcmp : 168 * (‖L‖ / 2) * δ * ‖dyn c q‖ ^ 2 ≤
        δ * (168 * ‖dyn c q‖ * ‖deriv (critical q) c‖) := by
      have h1 : 168 * (‖L‖ / 2) * δ * ‖dyn c q‖ ^ 2 =
          (168 * δ * ‖dyn c q‖) * ((‖L‖ / 2) * ‖dyn c q‖) := by ring
      have h2 : δ * (168 * ‖dyn c q‖ * ‖deriv (critical q) c‖) =
          (168 * δ * ‖dyn c q‖) * ‖deriv (critical q) c‖ := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hderiv_lb (by positivity)
    linarith
  exact ⟨q, Δ, g, hΔ, hRδ, hscale, htrans, hprod, hga, hginj, hg0, hinv⟩

end
end MandelbrotArea.Periods
