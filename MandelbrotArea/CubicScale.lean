module

public import MandelbrotArea.CubicRoots
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bounds on the normalized cubic

Using the two exact relations for the derivative p and the coefficient q
gives 3|q| ≤ |p|² without computing any cubic radicals.
-/

open Filter Set Metric Function MeasureTheory MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

namespace Label
variable (a : Label)

private lemma norm_relation (p : ℂ) :
    ‖3*p+10‖^2 = 6*‖p+5‖^2 + 3*‖p‖^2 - 50 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im]
  norm_num
  ring

public lemma q_relation : a.q*(3*a.p+10)=11 := by
  unfold q p
  linear_combination 27*(mem_roots.mp a.property)

public lemma sharp : 3*‖a.q‖ ≤ ‖a.p‖^2 := by
  have e := congrArg norm a.p_relation
  rw [norm_mul,norm_pow,show ‖(23:ℂ)‖ = 23 by norm_num] at e
  have d := congrArg norm a.q_relation
  rw [norm_mul,show ‖(11:ℂ)‖ = 11 by norm_num] at d
  have b : 33 ≤ ‖a.p‖^2 * ‖3*a.p+10‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,norm_relation]
    have l := mul_nonneg (sq_nonneg (‖a.p‖^2-100/9))
      (show 0 ≤ 3*‖a.p‖^2+50/3 by positivity)
    linarith [congrArg (fun v : ℝ ↦ v^2) e]
  have g : 0 < ‖3*a.p+10‖ := pos_of_mul_pos_right (by linarith : 0 < ‖a.q‖*‖3*a.p+10‖)
    (norm_nonneg _)
  exact (mul_le_mul_iff_left₀ g).mp (by linarith)

public lemma x_bound : ‖a.x‖ ≤ 1/24 := by
  have h := norm_pos_iff.mpr a.p_ne
  simp only [x,s,norm_div,norm_mul,norm_neg,show ‖(8:ℂ)‖ = 8 by norm_num]
  rw [div_le_iff₀ (by positivity)]
  linarith [a.sharp]

public lemma u_bound : ‖a.u‖ ≤ 1/5 := by
  have h := norm_pos_iff.mpr a.p_ne
  simp only [u,s,norm_div,norm_mul,norm_neg,show ‖(8:ℂ)‖ = 8 by norm_num]
  rw [div_le_iff₀ (by positivity)]
  have w := norm_sub_le (2*a.q) 1
  rw [show 2*a.q-1 = 3*(2*a.val+1) by unfold q; ring,norm_mul,norm_mul,
    show ‖(2:ℂ)‖ = 2 by norm_num,show ‖(3:ℂ)‖ = 3 by norm_num,norm_one] at w
  linarith [a.q_bound,a.p_bound]

public lemma v_bound : ‖a.v‖ ≤ 1/100 := by
  have h := norm_pos_iff.mpr a.p_ne
  simp only [v,s,norm_div,norm_pow,norm_mul,norm_neg,
    show ‖(8:ℂ)‖ = 8 by norm_num,show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [a.p_bound]

end Label

end
end MandelbrotArea.Three
