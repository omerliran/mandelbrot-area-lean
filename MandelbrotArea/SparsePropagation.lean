module

public import MandelbrotArea.IsolateCoefficient
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An isolated term cannot be large inside a continuation window

Subtract the isolated term and propagate smallness of the remaining
tail through a disk meeting both sides of the unit circle.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Fabry
noncomputable section

variable {ξ z a : ℂ} {s : Finset ℕ} {ε δ r h B M R : ℝ} {n j C : ℕ}
variable {f : ℂ → ℂ} {b : ℕ → ℂ} {L : ℕ} {u : ℝ}

public lemma radial_dist (w : ‖ξ‖ = 1) (a b : ℝ) :
    dist ((a:ℂ)*ξ) ((b:ℂ)*ξ) = |a-b| := by
  rw [dist_eq_norm,← sub_mul,norm_mul,w,mul_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]

public lemma radial_norm (w : ‖ξ‖ = 1) {a : ℝ} (p : 0 ≤ a) :
    ‖(a:ℂ)*ξ‖ = a := by
  rw [norm_mul,w,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]

public lemma propagate (w : ‖ξ‖ = 1) (p : 0 < h) (y : 13*h ≤ 1)
    (l : (1-h/2)^C ≤ 1/13)
    (t : Approx f ξ (13*h) B (C*n) b n ∅) :
    ‖b n‖*(1+h)^n ≤ 3*B + ‖b n‖ := by
  let x := ((1-h:ℝ):ℂ)*ξ
  let z := ((1+h:ℝ):ℂ)*ξ
  let F := fun u ↦ f u - b n * u^n
  have u := t.nonneg
  have a : 0 < 1-h/2 := by linarith
  have s : dist x ξ = h := by
    have := radial_dist w (1-h) 1
    simpa [x,sub_sub_cancel_left,abs_of_pos p] using this
  have o : ‖x‖ = 1-h := radial_norm w (by linarith)
  have d : ‖z‖ = 1+h := radial_norm w (by linarith)
  have g : z ∈ ball x (12*h/4) := by
    rw [mem_ball,radial_dist w,abs_lt]; constructor <;> linarith
  have e : ball x (12*h) ⊆ ball ξ (13*h) := ball_subset_ball' (by linarith)
  have l₁ : ball x (h/2) ⊆ ball x (12*h) := ball_subset_ball (by linarith)
  have a₁ : AnalyticOnNhd ℂ F (ball x (12*h)) :=
    fun v hv ↦ (t.analytic v (e hv)).sub (analyticAt_const.mul (analyticAt_id.pow _))
  have a₂ (v) (hv : v ∈ ball x (12*h)) : ‖F v‖ ≤ (B+‖b n‖)*2^n := by
    have q : ‖v‖ ≤ 2 := by
      have b := mem_ball.mp hv
      rw [dist_eq_norm] at b
      linarith [norm_sub_norm_le v x]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_pow,add_mul]
    exact add_le_add ((t.full _ (e hv)).trans
      (le_mul_of_one_le_right u (one_le_pow₀ (by norm_num)))) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) q n) (norm_nonneg _))
  have a₃ (v) (hv : v ∈ ball x (h/2)) : ‖F v‖ ≤ B*(1-h/2)^(C*n) := by
    have q : ‖v‖ ≤ 1-h/2 := by
      have b := mem_ball.mp hv
      rw [dist_eq_norm] at b
      linarith [norm_sub_norm_le v x]
    have g := t.tail _ (e (l₁ hv)) (by linarith)
    simp only [block,Finset.sum_empty,add_zero] at g
    exact g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) q _) u)
  obtain ⟨K,v,m,b₁⟩ := Periods.CenterCount.propagation_cost x (half_pos p)
    (show h/2 ≤ 12*h by linarith) n
  rw [show 1+12*h/(2*(h/2)) = 13 by field_simp; ring] at m
  have t₁ := b₁ F _ _ (by positivity) (by positivity) a₁ a₂ a₃ z g
  rw [mul_div_cancel_right₀ _ (by positivity)] at t₁
  have b₂ : K * (B*(1-h/2)^(C*n)) ≤ B := by
    rw [mul_left_comm,pow_mul]
    apply mul_le_of_le_one_right u
    refine le_trans (mul_le_mul m (pow_le_pow_left₀ (by positivity) l n)
      (by positivity) (by positivity)) ?_
    rw [← mul_pow,show (13:ℝ)*(1/13)=1 by norm_num,one_pow]
  have b₃ := t.full z (e (ball_subset_ball (by linarith : 12*h/4 ≤ 12*h) g))
  have b₄ := norm_sub_norm_le (b n * z^n) (f z)
  rw [norm_mul,norm_pow,d,norm_sub_rev] at b₄
  unfold F at t₁
  linarith

end
end MandelbrotArea.Fabry
