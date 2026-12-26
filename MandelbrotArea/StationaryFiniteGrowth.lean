module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Ray.Analytic.Analytic

/-!
# Two marked zeros and growth on large circles

Dividing out the zeros at zero and one gives a quadratic lower bound
for the maximum of the displacement on each circle. The derivative of
the entire product is bounded on the disk by its boundary values.
Integration to a maximizing point then gives an incompatible upper
bound, using only the two identities on that circle.
-/

open Set Metric Filter

namespace MandelbrotArea.Periods.Stationary

variable {v T q S : ℂ → ℂ} {R c C b : ℝ}

private lemma disk_bound {f : ℂ → ℂ} (a : Differentiable ℂ f) (p : 0 < R)
    (edge : ∀ x ∈ sphere (0:ℂ) R, ‖f x‖ ≤ b) :
    ∀ x ∈ closedBall (0:ℂ) R, ‖f x‖ ≤ b := by
  rw [← closure_ball _ p.ne']
  refine fun _ h ↦ Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_ball a.diffContOnCl ?_ h
  rw [frontier_ball _ p.ne']
  exact edge

private lemma two_zero_bound (av : Differentiable ℂ v) (z : v 0 = 0) (o : v 1 = 0)
    (d : deriv v 0 = 1) (big : 2 ≤ R)
    (peak : ∀ x ∈ sphere (0:ℂ) R, ‖v x‖ ≤ b) :
    R*(R-1) ≤ b := by
  let F := dslope (dslope v 0) 1
  have af : Differentiable ℂ F := fun x ↦ (av.analyticAt x).dslope.dslope.differentiableAt
  have one : dslope v 0 1 = 0 := by rw [dslope_of_ne _ one_ne_zero,slope_def_field,o,z]; simp
  have value : F 0 = -1 := by
    unfold F
    rw [dslope_of_ne _ zero_ne_one,slope_def_field,one,dslope_same,d]
    simp
  have rep (x : ℂ) : x * (x-1) * F x = v x := by
    rw [mul_assoc,show (x-1) * F x = dslope v 0 x from by
      simpa only [smul_eq_mul,one,sub_zero] using sub_smul_dslope (dslope v 0) 1 x]
    simpa only [smul_eq_mul,z,sub_zero] using sub_smul_dslope v 0 x
  have rp : 0 < R := by linarith only [big]
  have pos : 0 < R*(R-1) := mul_pos rp (by linarith only [big])
  have edge (x) (hx : x ∈ sphere (0:ℂ) R) : ‖F x‖ ≤ b / (R*(R-1)) := by
    have t := peak x hx
    have l := norm_sub_norm_le x 1
    rw [mem_sphere_zero_iff_norm.mp hx,norm_one] at l
    rw [← rep x,norm_mul,norm_mul,mem_sphere_zero_iff_norm.mp hx] at t
    rw [le_div_iff₀ pos,mul_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l rp.le)
      (norm_nonneg _)).trans t
  have h := disk_bound af rp edge 0 (mem_closedBall_self rp.le)
  rwa [value,norm_neg,norm_one,le_div_iff₀ pos,one_mul] at h

/-- A single circle with a common lower and upper scale bounds its own
radius. No information about the functions `q` and `S` inside is needed. -/
public theorem finite_growth_bound (av : Differentiable ℂ v) (aT : Differentiable ℂ T)
    (z : v 0 = 0) (o : v 1 = 0) (d : deriv v 0 = 1)
    (cp : 0 < c) (big : 2 ≤ R) (scale : 1 ≤ b)
    (h : ∀ x ∈ sphere (0:ℂ) R, T x = v x ^ 2 * q x ∧ deriv T x = v x * S x ∧
      c * b ≤ ‖q x‖ ∧ ‖S x‖ ≤ C * b) :
    c * (R - 1) ≤ ‖T 0‖ + C := by
  have rp : 0 < R := by linarith only [big]
  obtain ⟨x,hx,top⟩ := (isCompact_sphere (0:ℂ) R).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr rp.le) av.continuous.norm.continuousOn
  let M := ‖v x‖
  have peak (y) (hy : y ∈ sphere (0:ℂ) R) : ‖v y‖ ≤ M := top hy
  have low := two_zero_bound av z o d big peak
  have r1 : 1 ≤ R := by linarith only [big]
  have m1 : 1 ≤ M := (one_le_mul_of_one_le_of_one_le r1 (by linarith only [big])).trans low
  have dt : Differentiable ℂ (deriv T) := fun y ↦ (aT.analyticAt y).deriv.differentiableAt
  have edge (y) (hy : y ∈ sphere (0:ℂ) R) : ‖deriv T y‖ ≤ M * (C * b) := by
    obtain ⟨_,eq,_,up⟩ := h y hy
    rw [eq,norm_mul]
    exact mul_le_mul (peak y hy) up (norm_nonneg _) (norm_nonneg _)
  have step := (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ aT y) (disk_bound dt rp edge) (mem_closedBall_self rp.le)
      (sphere_subset_closedBall hx)
  rw [sub_zero,mem_sphere_zero_iff_norm.mp hx] at step
  have bottom : M^2 * (c*b) ≤ ‖T x‖ := by
    rw [(h x hx).1,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (h x hx).2.2.1 (sq_nonneg _)
  have mb := one_le_mul_of_one_le_of_one_le m1 scale
  have cost := le_mul_of_one_le_right (norm_nonneg (T 0))
    (one_le_mul_of_one_le_of_one_le mb r1)
  have linear : c * M ≤ (‖T 0‖ + C) * R := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le mb)
    linarith only [cost,bottom,norm_le_norm_sub_add (T x) (T 0),step]
  apply le_of_mul_le_mul_right _ rp
  exact (show c * (R-1) * R = c * (R*(R-1)) by ring).trans_le
    ((mul_le_mul_of_nonneg_left low cp.le).trans linear)

/-- Comparable power bounds at infinity contradict the two zeros
and unit slope of the displacement. -/
public theorem finite_growth {m : ℕ} (av : Differentiable ℂ v) (aT : Differentiable ℂ T)
    (z : v 0 = 0) (o : v 1 = 0) (d : deriv v 0 = 1)
    (dt : ∀ x, deriv T x = v x * S x) (cp : 0 < c)
    (h : ∀ᶠ R : ℝ in atTop, ∀ x ∈ sphere (0:ℂ) R,
      T x = v x ^ 2 * q x ∧ c * R ^ m ≤ ‖q x‖ ∧ ‖S x‖ ≤ C * R ^ m) :
    False := by
  obtain ⟨R,good,big,far⟩ := (h.and ((eventually_ge_atTop 2).and
    (eventually_gt_atTop ((‖T 0‖ + C)/c + 1)))).exists
  have scale : 1 ≤ R ^ m := one_le_pow₀ (by linarith only [big])
  have bound := finite_growth_bound (q := q) (C := C) av aT z o d cp big scale
    (fun x hx ↦ ⟨(good x hx).1,dt x,(good x hx).2⟩)
  have lt : (‖T 0‖ + C)/c < R - 1 := by linarith only [far]
  exact ((div_lt_iff₀ cp).mp lt).not_ge (by rwa [mul_comm] at bound)

end MandelbrotArea.Periods.Stationary
