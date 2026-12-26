module

public import MandelbrotArea.StationaryRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the unregularized sum over far poles

On the quarter circle the full differential is controlled by the chart
normalization, while only boundedly many nearby poles need to be removed.
Values at two opposite points now control the whole affine part of the
remaining sum.
-/

open Metric
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {I : Finset ℕ} {e b : ℕ → ℂ} {h : ℕ} {R M : ℝ} {w : ℂ}

private lemma quarter_term (mem : h ∈ I) (zero : e h = 0)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j))
    (m : 1 ≤ M) (coef : ∀ i ∈ I, ‖b i‖ ≤ 132*M)
    (hw : ‖w‖ = 1/4) (i : ℕ) (hi : i ∈ I) :
    ‖pole (e i) (b i) w‖ ≤ 544*M := by
  have d : 1/4 ≤ ‖w-e i‖ := by
    by_cases eq : i = h
    · rw [eq,zero,sub_zero,hw]
    have t := sep i hi h mem eq
    rw [zero,dist_zero_right] at t
    have j := norm_sub_norm_le (e i) w
    rw [norm_sub_rev] at j
    linarith only [j,t,hw]
  have a := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (1/4)^2)
    (pow_le_pow_left₀ (by norm_num) d 2)
  have bnd := div_le_div_of_nonneg_left (norm_nonneg (b i)) (by norm_num) d
  unfold pole
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_pow,norm_one,norm_div]
  linarith only [m,coef i hi,a,bnd]

private lemma affine_bound {A B : ℂ} {D : ℝ}
    (bound : ∀ z : ℂ, ‖z‖ = 1/4 → ‖A+B*z‖ ≤ D)
    (hw : ‖w‖ ≤ R) : ‖A+B*w‖ ≤ (1+4*R)*D := by
  have p := bound (1/4) (by norm_num)
  have n := bound (-(1/4)) (by norm_num)
  have a := norm_add_le_of_le p n
  have b := norm_sub_le_of_le p n
  rw [show A+B*(1/4)+(A+B*(-(1/4))) = 2*A by ring,norm_mul,Complex.norm_two] at a
  rw [show A+B*(1/4)-(A+B*(-(1/4))) = B/2 by ring,norm_div,Complex.norm_two] at b
  have c : ‖B‖ ≤ 4*D := by linarith only [b]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  linarith only [a,mul_le_mul c hw (norm_nonneg w) ((norm_nonneg B).trans c)]

/-- Uniform analytic control on the disk after removing all poles
through twice the disk radius. The bound is relative to the same
normalization as the original quarter-circle estimate. -/
public theorem far (R : ℝ) (r : 1 ≤ R) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {I : Finset ℕ} {e b : ℕ → ℂ} {h : ℕ} {M : ℝ} {Q : ℂ → ℂ},
      h ∈ I → e h = 0 →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j)) → 1 ≤ M →
      (∀ i ∈ I, ‖b i‖ ≤ 132*M) → (∀ w, Q w = ∑ i ∈ I, pole (e i) (b i) w) →
      (∀ w ∈ sphere (0:ℂ) (1/4), ‖Q w‖ ≤ 16*M) →
      let F := fun w ↦ ∑ i ∈ I.filter (fun i ↦ ¬ ‖e i‖ ≤ 2*R), pole (e i) (b i) w
      AnalyticOnNhd ℂ F (ball 0 R) ∧ ∀ w ∈ ball (0:ℂ) R, ‖F w‖ ≤ L*M := by
  have rp := zero_lt_one.trans_le r
  obtain ⟨N,count⟩ := disk_count (2*R) (by positivity)
  obtain ⟨C,cp,approx⟩ := remainder
  let D := 16 + N*544 + C*R^2
  have d : 1 ≤ D := by
    unfold D
    linarith only [show (0:ℝ) ≤ N*544 by positivity,show 0 ≤ C*R^2 by positivity]
  refine ⟨C*R^2+(1+4*R)*D,le_add_of_nonneg_of_le (by positivity)
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) d),?_⟩
  intro I e b h M Q mem zero sep m coef form edge
  let P := fun i ↦ ‖e i‖ ≤ 2*R
  let J := I.filter P
  let K := I.filter fun i ↦ ¬ P i
  let F := fun w ↦ ∑ i ∈ K, pole (e i) (b i) w
  have j : J ⊆ I := Finset.filter_subset _ _
  have k : K ⊆ I := Finset.filter_subset _ _
  have size := count J e (fun i x l y ↦ sep i (j x) l (j y))
    (fun _ x ↦ (Finset.mem_filter.mp x).2)
  obtain ⟨an,A,B,err⟩ := approx R M r m K e b (fun i x l y ↦ sep i (k x) l (k y))
    (fun i x ↦ coef i (k x)) (fun _ x ↦ le_of_not_ge (Finset.mem_filter.mp x).2)
  have ab (w : ℂ) (hw : ‖w‖ = 1/4) : ‖A+B*w‖ ≤ D*M := by
    have near : ‖∑ i ∈ J, pole (e i) (b i) w‖ ≤ N*(544*M) := by
      apply (norm_sum_le _ _).trans
      refine (Finset.sum_le_card_nsmul _ _ (544*M) (fun i x ↦
        quarter_term mem zero sep m coef hw i (j x))).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)
    have eq : F w = Q w - ∑ i ∈ J, pole (e i) (b i) w := by
      rw [form,← Finset.sum_filter_add_sum_filter_not I P,add_sub_cancel_left]
    have bound : ‖F w‖ ≤ 16*M + N*(544*M) := by
      rw [eq]
      exact norm_sub_le_of_le (edge w (mem_sphere_zero_iff_norm.mpr hw)) near
    have delta : ‖F w - (A+B*w)‖ ≤ C*R^2*M := err w (by linarith only [r,hw])
    rw [norm_sub_rev] at delta
    apply (norm_le_norm_sub_add _ (F w)).trans
    exact (add_le_add delta bound).trans_eq (by unfold D; ring)
  refine ⟨an,?_⟩
  intro w hw
  have s := (mem_ball_zero_iff.mp hw).le
  exact (norm_le_norm_sub_add (F w) (A+B*w)).trans
    ((add_le_add (err w s) (affine_bound ab s)).trans_eq (by ring))

end
end MandelbrotArea.Periods.Stationary
