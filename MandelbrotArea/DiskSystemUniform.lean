module

public import MandelbrotArea.DiskSystemBasic
import MandelbrotArea.ReverseGrowth
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform comparison of distances on a closed subdisk

For the lower bound, center a ball at one point with radius proportional
to the distance between the two points. Its image omits the other image
point, so the quarter theorem gives a lower bound for the image distance.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {r : ℝ} {z w : ℂ} {f : ℂ → ℂ}

private lemma inner_derivative (h : DiskMap f (f '' disk)) (q : r < 1)
    (hz : z ∈ closedBall (0:ℂ) r) :
    ‖deriv f z‖ ≤ 2 / (1-r)^3 * ‖deriv f 0‖ := by
  have l := mem_closedBall_zero_iff.mp hz
  have p := sub_pos.mpr q
  refine (Univalent.derivative_upper h.analytic h.bij.injOn (l.trans_lt q)).trans ?_
  rw [div_mul_eq_mul_div, mul_comm (2 : ℝ)]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith only [l,q]) (norm_nonneg _))
    (by positivity) (pow_le_pow_left₀ p.le (sub_le_sub_left l 1) 3)

private lemma inner_separation (h : DiskMap f (f '' disk)) (p : 0 < r) (q : r < 1)
    (hz : z ∈ closedBall (0:ℂ) r) (hw : w ∈ closedBall (0:ℂ) r) :
    ‖deriv f 0‖ * dist z w ≤ 64 / (1-r)^2 * dist (f z) (f w) := by
  have t := sub_pos.mpr q
  have d : dist z w ≤ 2 := by
    have a := dist_triangle z 0 w
    rw [dist_comm 0 w] at a
    linarith only [a,mem_closedBall.mp hz,mem_closedBall.mp hw,q]
  let ρ := (1-r) * dist z w / 2
  have small : ρ ≤ 1-r := by
    unfold ρ
    linarith only [mul_le_mul_of_nonneg_left d t.le]
  have away : ρ ≤ dist z w := by
    unfold ρ
    linarith only [mul_nonneg p.le (dist_nonneg (x := z) (y := w)), dist_nonneg (x := z) (y := w)]
  have sub : ball w ρ ⊆ disk := by
    intro x hx
    exact mem_ball.mpr ((dist_triangle x w 0).trans_lt (by
      linarith only [mem_ball.mp hx,small,mem_closedBall.mp hw]))
  have bound : ρ * ‖deriv f w‖ / 4 ≤ dist (f z) (f w) := by
    by_contra! l
    obtain ⟨x,hx,e⟩ := koebe_quarter' (h.analytic.mono sub) (h.bij.injOn.mono sub)
      (mem_ball.mpr l)
    have k := h.bij.injOn (sub hx) (closedBall_subset_ball q hz) e
    exact away.not_gt (k ▸ mem_ball.mp hx)
  have l := mem_closedBall_zero_iff.mp hw
  have derivBound := (mul_le_mul_of_nonneg_right (sub_le_sub_left l 1)
    (norm_nonneg (deriv f 0))).trans
    (Univalent.reverse_growth h.analytic h.bij.injOn (l.trans_lt q)).2
  have s := mul_le_mul_of_nonneg_left derivBound
    (show 0 ≤ (1-r) * dist z w by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  unfold ρ at bound
  linarith only [s,bound]

/-- A single distortion constant works for every univalent chart on
the unit disk after division of distances by its central scale. -/
public theorem disk_uniform (r : ℝ) (p : 0 < r) (q : r < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : ℂ → ℂ}, DiskMap f (f '' disk) →
      ∀ z ∈ closedBall (0:ℂ) r, ∀ w ∈ closedBall (0:ℂ) r,
      dist (f z) (f w) ≤ C * ‖deriv f 0‖ * dist z w ∧
      ‖deriv f 0‖ * dist z w ≤ C * dist (f z) (f w) := by
  let C := max 1 (max (2 / (1-r)^3) (64 / (1-r)^2))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro f h z hz w hw
  constructor
  · have c : 2 / (1-r)^3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ (h.analytic _ (closedBall_subset_ball q hx)).differentiableAt)
      (fun x hx ↦ (inner_derivative h q hx).trans
        (mul_le_mul_of_nonneg_right c (norm_nonneg _))) hw hz
  · have c : 64 / (1-r)^2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    exact (inner_separation h p q hz hw).trans (mul_le_mul_of_nonneg_right c dist_nonneg)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
