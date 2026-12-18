module

public import MandelbrotArea.OddDistortion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A radius estimate even in the absolute multiplier

The source has odd symmetry. Its distortion depends on the square
of the disk coordinate, so the loss in the conformal radius starts
at second order.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

variable {φ ψ : ℂ → ℂ} {k : ℝ}

private lemma compare {a b d t x y : ℝ} (hx : 0 < x) (hy : 0 < y) (p : 0 < k)
    (u : y*a ≤ x^2*d) (v : d ≤ k*x*b) (s : b*y^3 ≤ t*x) :
    y^4*a ≤ x^4*k*t := by
  calc
    _ = y^3*(y*a) := by ring
    _ ≤ y^3*(x^2*(k*x*b)) := mul_le_mul_of_nonneg_left
      (u.trans (mul_le_mul_of_nonneg_left v (sq_nonneg _))) (by positivity)
    _ = x^3*k*(b*y^3) := by ring
    _ ≤ x^3*k*(t*x) := mul_le_mul_of_nonneg_left s (by positivity)
    _ = _ := by ring

namespace Pull
variable (h : Pull c p n U V φ ψ w)
include h

public lemma radius_even (b : 0 < ‖mulAt c p (n+1)‖) (pos : 0 < k)
    (l : k*‖mulAt c p (n+1)‖ < 1)
    (m : 2*‖w‖ ≤ k*‖mulAt c p (n+1)‖*(1+‖w‖^2)) :
    (1-(k*‖mulAt c p (n+1)‖)^2)^2 ≤ k*‖dyn c n‖*‖deriv φ 0‖ := by
  have x : 0 < 1+‖w‖^2 := by positivity
  have y := mem_ball_zero_iff.mp (disk_square h.inside)
  rw [norm_pow] at y
  have u := sub_pos.mpr y
  have v : ‖deriv φ w‖ ≤ k*(1+‖w‖^2)*‖deriv ψ (w^2)‖ := by
    have j := congrArg norm h.tangent
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_two] at j
    apply le_of_mul_le_mul_left _ b
    linarith [mul_le_mul_of_nonneg_right m (norm_nonneg (deriv ψ (w^2)))]
  have s := Univalent.derivative_upper h.target.analytic h.target.bij.injOn
    (mem_ball_zero_iff.mp (disk_square h.inside))
  rw [norm_pow,le_div_iff₀ (pow_pos u _)] at s
  have t := compare x u pos (h.odd_derivative h.inside) v s
  rw [h.toCharts.derivative,norm_mul,norm_pow] at t
  have r : (1-(k*‖mulAt c p (n+1)‖)^2)*(1+‖w‖^2)^2 ≤ (1-‖w‖^2)^2 := by
    linarith [pow_le_pow_left₀ (by positivity) m 2]
  have p := sub_pos.mpr (pow_lt_one₀ (mul_pos pos b).le l (by decide : 2 ≠ 0))
  have e := pow_le_pow_left₀ (by positivity) r 2
  rw [mul_pow,← pow_mul,← pow_mul,show 2*2 = (4:ℕ) by decide] at e
  apply le_of_mul_le_mul_right _ h.source_radius
  apply le_of_mul_le_mul_left _ (pow_pos x 4)
  linarith [mul_le_mul_of_nonneg_right e (norm_nonneg (deriv φ 0))]

end Pull

public lemma Phase.radius_even (h : Phase c p n) (u : 1 < k) (l : k*‖mulAt c p (n+1)‖ < 1) :
    ∃ U V φ ψ, Charts c n U V φ ψ ∧ (∀ x ∈ V, Approaches c p (n+1) x) ∧
      (1-(k*‖mulAt c p (n+1)‖)^2)^2 ≤ k*‖dyn c n‖*‖deriv φ 0‖ := by
  rcases (norm_nonneg (mulAt c p (n+1))).eq_or_lt with b|b
  · simpa [← b] using h.radius u l
  obtain ⟨U,V,φ,ψ,w,d,y,m⟩ := h.almost_in u l
  exact ⟨U,V,φ,ψ,d.toCharts,y,d.radius_even b (zero_lt_one.trans u) l m⟩

end
end MandelbrotArea.Periods.ReturnJet
