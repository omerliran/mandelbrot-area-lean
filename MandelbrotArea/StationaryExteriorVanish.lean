module

public import MandelbrotArea.StationaryFiniteGrowth
public import MandelbrotArea.StationaryPowerGrowth
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vanishing from exterior estimates

Decay on increasing disks forces the derivative coefficient to vanish.
For nonnegative orders the two marked zeros contradict the growth
bound on a single sufficiently large circle. In the periodic case,
compactness modulo the period supplies the bound on the middle strip.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

variable {v T S q : ℂ → ℂ} {m : ℤ} {R₀ L C : ℝ}

/-- The exterior estimate rules out a nonzero derivative coefficient
at every integral order of the original differential. -/
public theorem exterior_vanish (av : Differentiable ℂ v) (aT : Differentiable ℂ T)
    (z : v 0 = 0) (o : v 1 = 0) (d : deriv v 0 = 1)
    (dt : ∀ x, deriv T x = v x * S x) (lp : 0 < L) (cp : 0 < C)
    (eq : ∀ x : ℂ, R₀ < ‖x‖ → T x = v x ^ 2 * q x ∧ L * ‖x‖ ^ m ≤ ‖q x‖)
    (ctrl : ∀ᶠ R : ℝ in atTop, ∀ x : ℂ, ‖x‖ ≤ R → ‖S x‖ ≤ C * (1/R^2 + R^m)) :
    ∀ x : ℂ, S x = 0 := by
  rcases lt_or_ge m 0 with neg|pos
  · have t : Tendsto (fun R : ℝ ↦ 1/R^2) atTop (𝓝 0) := by
      simpa only [one_div,Pi.inv_apply] using!
        (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).inv_tendsto_atTop
    have lim : Tendsto (fun R : ℝ ↦ C * (1/R^2 + R^m)) atTop (𝓝 0) := by
      simpa only [zero_add,mul_zero] using (t.add (tendsto_zpow_atTop_zero neg)).const_mul C
    intro x
    apply norm_le_zero_iff.mp
    exact ge_of_tendsto lim ((ctrl.and (eventually_ge_atTop ‖x‖)).mono
      fun _ h ↦ h.1 x h.2)
  obtain ⟨R,up,out,big,far⟩ := (ctrl.and ((eventually_gt_atTop R₀).and
    ((eventually_ge_atTop 2).and (eventually_gt_atTop ((‖T 0‖ + 2*C)/L + 1))))).exists
  have r1 : 1 ≤ R := by linarith only [big]
  have scale := one_le_zpow₀ r1 pos
  have short : 1/R^2 ≤ R^m := (div_le_self zero_le_one (one_le_pow₀ r1)).trans scale
  have bound := finite_growth_bound (q := q) (S := S) (C := 2*C) av aT z o d lp big scale
    (fun x hx ↦ by
      have r := mem_sphere_zero_iff_norm.mp hx
      obtain ⟨val,lo⟩ := eq x (out.trans_eq r.symm)
      rw [r] at lo
      refine ⟨val,dt x,lo, (up x r.le).trans ?_⟩
      linarith only [mul_le_mul_of_nonneg_left short cp.le])
  have lt : (‖T 0‖ + 2*C)/L < R - 1 := by linarith only [far]
  exact ((div_lt_iff₀ lp).mp lt).not_ge (by rwa [mul_comm] at bound) |>.elim

private lemma middle_strip (av : Differentiable ℂ v) (per : Function.Periodic v 1)
    (R₀ : ℝ) : ∃ B : ℝ, ∀ x : ℂ, |x.im| ≤ R₀ → ‖v x‖ ≤ B := by
  obtain ⟨B,h⟩ := (isCompact_closedBall (0:ℂ) (1+R₀)).exists_bound_of_continuousOn
    av.continuous.continuousOn
  refine ⟨B,fun x hx ↦ ?_⟩
  rw [← per.sub_int_mul_eq ⌊x.re⌋,mul_one]
  apply h
  rw [mem_closedBall,dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.intCast_re,Complex.intCast_im,sub_zero,
    abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x.re))]
  linarith only [hx,Int.lt_floor_add_one x.re]

/-- A bounded derivative coefficient and a uniform positive lower
bound on both ends would force the periodic displacement to be constant. -/
public theorem periodic_growth_false (av : Differentiable ℂ v) (aT : Differentiable ℂ T)
    (z : v 0 = 0) (_o : v 1 = 0) (d : deriv v 0 = 1)
    (dt : ∀ x, deriv T x = v x * S x) (lp : 0 < L)
    (per : Function.Periodic v 1) (sb : ∀ x, ‖S x‖ ≤ C)
    (eq : ∀ x : ℂ, R₀ < |x.im| → T x = v x ^ 2 * q x ∧ L ≤ ‖q x‖) :
    False := by
  obtain ⟨B,mid⟩ := middle_strip av per R₀
  let D := max (max 1 B) ((‖T 0‖ + C)/L)
  have one : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have cp := (norm_nonneg _).trans (sb 0)
  have growth (w : ℂ) : ‖v w‖ ≤ D * (1+‖w‖)^1 := by
    let R := 1 + ‖w‖
    have r1 : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have rp := zero_le_one.trans r1
    have center : (0:ℂ) ∈ closedBall 0 R := mem_closedBall_self rp
    obtain ⟨x,hx,top⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMaxOn
      ⟨0,center⟩ av.continuous.norm.continuousOn
    have peak (y) (hy : y ∈ closedBall (0:ℂ) R) : ‖v y‖ ≤ ‖v x‖ := top hy
    rw [pow_one]
    refine (peak w (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_left zero_le_one))).trans ?_
    rcases le_or_gt ‖v x‖ D with small|large
    · exact small.trans (le_mul_of_one_le_right (zero_le_one.trans one) r1)
    have m1 := one.trans large.le
    have out : R₀ < |x.im| := by
      by_contra! h
      exact large.not_ge ((mid x h).trans ((le_max_right 1 B).trans (le_max_left _ _)))
    have slope (y) (hy : y ∈ closedBall (0:ℂ) R) : ‖deriv T y‖ ≤ ‖v x‖ * C := by
      rw [dt,norm_mul]
      exact mul_le_mul (peak y hy) (sb y) (norm_nonneg _) (norm_nonneg _)
    have step := (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ aT y) slope center hx
    rw [sub_zero] at step
    have move := step.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx)
      (mul_nonneg (norm_nonneg _) cp))
    have lower : ‖v x‖^2 * L ≤ ‖T x‖ := by
      rw [(eq x out).1,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (eq x out).2 (sq_nonneg _)
    have cost := le_mul_of_one_le_right (norm_nonneg (T 0))
      (one_le_mul_of_one_le_of_one_le m1 r1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right (max 1 B) _) rp)
    rw [div_mul_eq_mul_div,le_div_iff₀ lp]
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le m1)
    linarith only [cost,lower,norm_le_norm_sub_add (T x) (T 0),move]
  have constant := periodic_growth_pow (n := 1) av per ⟨D,fun w _ ↦ growth w⟩
  have zero : v = fun _ ↦ (0:ℂ) := funext fun w ↦ (constant w).trans z
  rw [zero,deriv_const] at d
  exact zero_ne_one d

end MandelbrotArea.Periods.Stationary
