module

public import MandelbrotArea.TransportTaylor
import Mathlib.Analysis.Complex.Schwarz
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A general center estimate using a first order comparison
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

namespace Translation

variable {T S : ℝ}

public structure Comparison (a : ℂ) (n : ℕ) (r K : ℝ) : Prop where
  pos : 0 < r
  linear : ‖deriv (critical n) a‖*r = 2*‖critical n a‖
  error : ∀ c, dist c a < 2*r →
    ‖critical n c-critical n a-deriv (critical n) a*(c-a)‖ < ‖critical n a‖
  earlier : ∀ c, dist c a < 2*r → ∀ i < n, critical i c ≠ 0
  derivative : ∀ c, dist c a < 2*r → ‖dyn c n‖ ≤ K*‖dyn a n‖

namespace Comparison
variable {K : ℝ} (h : Comparison a n r K)
include h

public theorem locate : ∃ w ∈ closedBall a r, critical n w = 0 := by
  apply Return.zero_of_comparison (G := fun z ↦ deriv (critical n) a*(z-a)) h.pos
    (critical_entire n) (by fun_prop) (mem_closedBall_self h.pos.le) (by simp)
  intro w hw
  rw [mem_sphere] at hw
  have t := h.error w (by linarith [h.pos])
  have k := norm_sub_norm_le (critical n w - deriv (critical n) a*(w-a)) (critical n a)
  rw [sub_right_comm] at k
  rw [norm_mul (deriv (critical n) a),← dist_eq_norm w a,hw,h.linear]
  linarith

public lemma nearby (l : dist c a < 2*r) : ‖critical n c‖ ≤ 6*‖critical n a‖ := by
  have t := h.error c l
  have k := norm_sub_norm_le (critical n c-critical n a) (deriv (critical n) a*(c-a))
  rw [norm_mul,← dist_eq_norm c a] at k
  linarith [h.linear,norm_sub_norm_le (critical n c) (critical n a),
    mul_le_mul_of_nonneg_left l.le (norm_nonneg (deriv (critical n) a))]

public lemma slope (hw : w ∈ closedBall a r) (e : critical n w = 0) :
    ‖deriv (critical n) w‖*r ≤ 6*‖critical n a‖ := by
  have b : MapsTo (critical n) (ball w r) (closedBall (critical n w) (6*‖critical n a‖)) := by
    rw [e]
    intro x hx
    exact mem_closedBall_zero_iff.mpr (h.nearby
      (by linarith [dist_triangle x w a,mem_ball.mp hx,mem_closedBall.mp hw]))
  exact (le_div_iff₀ h.pos).mp (Complex.norm_deriv_le_div_of_mapsTo_ball
    (critical_entire n).differentiableOn b h.pos)

public theorem center : ∃ C : ↑components, period C = n+1 ∧
    dist a (central C).val ≤ r ∧ Periods.score a C ≤ (6*K*‖dyn a (n+1)‖)^2 := by
  obtain ⟨w,hw,e⟩ := h.locate
  have d := mem_closedBall.mp hw
  have b : dist w a < 2*r := by linarith [h.pos]
  obtain ⟨C,k,v,j⟩ := Return.component e (h.earlier w b)
  refine ⟨C,k,by rw [v,dist_comm]; exact d,?_⟩
  rw [Periods.score,j,v,dist_comm]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [centerDerivative,norm_mul,norm_mul,dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  have y := (mul_le_mul_of_nonneg_left d (norm_nonneg (deriv (critical n) w))).trans
    (h.slope hw e)
  have p := h.derivative w b
  have u := mul_le_mul p y (by positivity) ((norm_nonneg _).trans p)
  linarith only [u]

end Comparison

end Translation

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
