module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear growth at the ends of a periodic strip

A compact cell supplies the missing bound in the middle. Applying
Cauchy's estimate at a radius depending on the center bounds the
derivative globally. Liouville makes the function affine, and its
period forces the linear term to vanish.
-/

open Set Metric

namespace MandelbrotArea.Periods.Stationary

variable {f : ℂ → ℂ}

private lemma middle_bound (cont : Continuous f) (per : Function.Periodic f 1) :
    ∃ B : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖f z‖ ≤ B := by
  obtain ⟨B,h⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn cont.continuousOn
  refine ⟨B,fun z hz ↦ ?_⟩
  rw [← per.sub_int_mul_eq ⌊z.re⌋,mul_one]
  apply h
  rw [mem_closedBall,dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.intCast_re,Complex.intCast_im,sub_zero,
    abs_of_nonneg (sub_nonneg.mpr (Int.floor_le z.re))]
  linarith only [hz,Int.lt_floor_add_one z.re]

/-- An entire function of period one and at most linear growth at
both ends of the strip is constant. -/
public theorem strip_linear (an : Differentiable ℂ f) (per : Function.Periodic f 1)
    (growth : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖f z‖ ≤ C * (1 + |z.im|)) :
    ∀ z : ℂ, f z = f 0 := by
  obtain ⟨C,high⟩ := growth
  obtain ⟨B,mid⟩ := middle_bound an.continuous per
  let D := max (max 0 B) C
  have nn : 0 ≤ D := (le_max_left _ B).trans (le_max_left _ C)
  have global (w : ℂ) : ‖f w‖ ≤ D * (1 + ‖w‖) := by
    rcases le_total |w.im| 1 with h|h
    · exact (mid w h).trans (((le_max_right 0 B).trans (le_max_left _ C)).trans
        (le_mul_of_one_le_right nn (le_add_of_nonneg_right (norm_nonneg w))))
    exact (high w h).trans
      (mul_le_mul (le_max_right _ _) (add_le_add_right (Complex.abs_im_le_norm w) _)
        (by positivity) nn)
  have bound : Bornology.IsBounded (range (deriv f)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2*D,?_⟩
    rintro _ ⟨z,rfl⟩
    have pos : 0 < 1 + ‖z‖ := by positivity
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (C := 2*D*(1+‖z‖)) pos an.diffContOnCl ?_).trans_eq (mul_div_cancel_right₀ _ pos.ne')
    intro w hw
    have l : ‖w‖ ≤ 1 + ‖z‖ + ‖z‖ := by
      rw [← mem_sphere_iff_norm.mp hw]
      simpa only [sub_add_cancel] using norm_add_le (w-z) z
    exact (global w).trans (by linarith only [mul_le_mul_of_nonneg_left l nn])
  have da : Differentiable ℂ (deriv f) := fun z ↦ (an.analyticAt z).deriv.differentiableAt
  obtain ⟨m,dm⟩ := da.exists_const_forall_eq_of_bounded bound
  have line (z : ℂ) : HasDerivAt (fun w ↦ w*m) m z := by
    simpa only [one_mul] using (hasDerivAt_id' z).mul_const m
  have d (z : ℂ) : HasDerivAt (fun w ↦ f w - w*m) 0 z := by
    simpa only [dm,sub_self] using! (an z).hasDerivAt.sub (line z)
  have eq := is_const_of_deriv_eq_zero (fun z ↦ (d z).differentiableAt) (fun z ↦ (d z).deriv)
  have zero : m = 0 := by simpa only [per.eq,one_mul,zero_mul,sub_zero,sub_eq_self] using eq 1 0
  intro z
  simpa only [zero,mul_zero,sub_zero] using eq z 0

/-- The squared-norm bound for the difference of the two reciprocals
also suffices at both ends. -/
public theorem strip_constant (an : Differentiable ℂ f) (per : Function.Periodic f 1)
    (growth : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖f z‖^2 ≤ C * (1 + |z.im|)) :
    ∀ z : ℂ, f z = f 0 := by
  obtain ⟨C,h⟩ := growth
  refine strip_linear an per ⟨C+1,fun z hz ↦ ?_⟩
  linarith only [h z hz,hz,sq_nonneg (‖f z‖ - 1/2)]

end MandelbrotArea.Periods.Stationary
