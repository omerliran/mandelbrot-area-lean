module

public import MandelbrotArea.PassageWindow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparing the inverse equation with a linear equation

In normalized coordinates the target preimage equation has an
error strictly smaller than the test radius times the slope.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}
variable {D a ρ τ s u y : ℂ} {B : ℝ}
variable {W : Window}

namespace Prepared
variable (h : Prepared W c D r d B H m)
include h

public lemma varying (hs : ‖s‖ ≤ 4) (hy : ‖y‖ ≤ 21) :
    ‖(W.param s - H (W.param s,W.r*y)) - (W.a - H (W.a,W.r*y)) -
      D*(W.param s - W.a)‖ ≤ 4 * ‖W.r‖^2 / 50000 := by
  apply (h.variation h.close (h.target hy) (h.near hs)).trans
  apply (mul_le_mul_of_nonneg_left (param_dist W hs) (by positivity : 0 ≤ ‖D‖/50000)).trans_eq
  rw [← h.shift]; ring

public lemma stable (hy : ‖y‖ ≤ 21) :
    ‖H (W.a,W.r*y) - W.a - W.r * (W.r*y)‖ ≤ 441 * ‖W.r‖^2 / 5000000 := by
  have k := h.quadratic h.close (h.target hy)
  rw [h.diagonal,h.phase,norm_mul,mul_pow] at k
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 2)
    (sq_nonneg ‖W.r‖)
  exact k.trans (by linarith)

public theorem residual (hs : ‖s‖ ≤ 4) (hy : ‖y‖ ≤ 21) (u : ℂ) :
    ‖H (W.param s,W.r*y) - (W.r^2*u+W.param s) - W.r^2 * (y-(s+u))‖ < ‖W.r‖^2/1000 := by
  have e : D * (W.param s-W.a) = W.r^2*s := by
    rw [Window.param,add_sub_cancel_left,← mul_assoc,h.parameter]
  have z : H (W.param s,W.r*y) - (W.r^2*u+W.param s) - W.r^2 * (y-(s+u)) =
      (H (W.a,W.r*y) - W.a - W.r * (W.r*y)) -
      ((W.param s - H (W.param s,W.r*y)) - (W.a - H (W.a,W.r*y)) -
        D*(W.param s - W.a)) := by rw [e]; ring
  rw [z]
  exact (norm_sub_le _ _).trans_lt ((add_le_add (h.stable hy) (h.varying hs hy)).trans_lt
    (by linarith [sq_pos_of_pos W.pos_r]))

public theorem solve (hs : ‖s‖ ≤ 4) (hu : ‖u‖ ≤ 16) :
    ∃ y, ‖y-(s+u)‖ ≤ 1/1000 ∧ ‖y‖ ≤ 21 ∧ H (W.param s,W.r*y) = W.r^2*u+W.param s := by
  let F := fun y ↦ H (W.param s,W.r*y) - (W.r^2*u+W.param s)
  let L := fun y ↦ W.r^2 * (y-(s+u))
  have p : (0:ℝ) < 1/1000 := by norm_num
  have small (y : ℂ) (t : y ∈ closedBall (s+u) (1/1000)) : ‖y‖ ≤ 21 := by
    rw [mem_closedBall,dist_eq_norm] at t
    linarith [norm_add_le s u,norm_sub_norm_le y (s+u)]
  have k (y) (t : y ∈ closedBall (s+u) (1/1000)) : DifferentiableAt ℂ F y := by
    have a := (h.back _ _ (h.inside hs) (h.target (small _ t))).analytic
    have b : AnalyticAt ℂ (fun y ↦ H (W.param s,W.r*y)) y :=
      a.comp_of_eq (analyticAt_const.prod (analyticAt_const.mul analyticAt_id)) rfl
    exact (b.sub analyticAt_const).differentiableAt
  have l : Differentiable ℂ L := fun _ ↦ (differentiableAt_const _).mul
    (differentiableAt_id.sub (differentiableAt_const _))
  obtain ⟨y,t,z⟩ := Return.local_zero_of_positive p k (fun z _ ↦ l z)
    (mem_closedBall_self p.le) (by simp [L]) (by
      intro y t
      apply Return.quotient
      apply (h.residual hs (small y (sphere_subset_closedBall t)) u).trans_eq
      rw [show L y = W.r^2*(y-(s+u)) from rfl,norm_mul,norm_pow,← dist_eq_norm,mem_sphere.mp t]
      ring)
  exact ⟨y,by rw [← dist_eq_norm]; exact t,small y t,sub_eq_zero.mp z⟩

end Prepared

end
end MandelbrotArea.Periods.Renorm.Landing
