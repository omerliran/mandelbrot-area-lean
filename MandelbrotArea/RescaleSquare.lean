module

public import MandelbrotArea.RescaleGrowth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# The square root gives uniform control of a nonzero function of linear growth
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- The bound on a disk of radius M² times the unit scale grows
linearly with that radius. Taking a square root before applying
Schwarz recovers a bound on the smaller disk independent of M. -/
public theorem root_close {M C : ℝ} (d0 : 0 < d) (a : 1 ≤ C) (b : 1 ≤ M)
    (e : 32*C^2*T ≤ M)
    (h : AnalyticOnNhd ℂ f (ball w (M^2*d)))
    (z : ∀ y ∈ ball w (M^2*d), f y ≠ 0)
    (l : ∀ y ∈ ball w (M^2*d), ‖f y‖ ≤ C*M^2) (m : ‖f w‖ ≤ C)
    (u : x ∈ ball w (T*d)) : ‖f x‖ ≤ ‖f w‖ + 1/4 := by
  have c := one_pos.trans_le a
  have t := one_pos.trans_le b
  have q : 0 < T := pos_of_mul_pos_left (pos_of_mem_ball u) d0.le
  have v : T ≤ M^2 := by
    linarith only [e,sq_nonneg (M-1),b,q,
      mul_le_mul_of_nonneg_right (one_le_pow₀ a (n:=2)) q.le]
  let S := ball w (M^2*d)
  have p : 0 < M^2*d := by positivity
  have X : x ∈ S := ball_subset_ball (mul_le_mul_of_nonneg_right v d0.le) u
  have W : w ∈ S := mem_ball_self p
  obtain ⟨g,G,_,r⟩ := h.exists_root z (n:=2) (by decide)
  have l' (y) (Y : y ∈ S) : ‖g y‖ ≤ C*M := by
    have k := l y Y
    rw [r y Y,norm_pow] at k
    by_contra! E
    linarith only [k,pow_lt_pow_left₀ E (by positivity) (by decide : (2:ℕ) ≠ 0),
      mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith only [a]) (sq_nonneg M)]
  have j : MapsTo g S (closedBall (g w) (2*(C*M))) := fun y Y ↦ by
    rw [mem_closedBall,dist_eq_norm];exact (norm_sub_le _ _).trans (by
      linarith only [l' y Y,l' w W])
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball G.differentiableOn j X
  rw [div_mul_eq_mul_div,le_div_iff₀ p] at k
  have D : 16*C*dist (g x) (g w) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < M^2*d by positivity)
    linarith only [mul_le_mul_of_nonneg_left k c.le,
      mul_le_mul_of_nonneg_right (mem_ball.mp u).le (show 0 ≤ C^2*M by positivity),
      mul_le_mul_of_nonneg_right e (show 0 ≤ M*d by positivity)]
  rw [r w W,norm_pow] at m
  have P : ‖g w‖ ≤ C := by nlinarith only [a,m,norm_nonneg (g w)]
  have E : dist (g x) (g w) ≤ 1 := by
    linarith only [D,mul_le_mul_of_nonneg_right a (dist_nonneg (x:=g x) (y:=g w))]
  rw [r w W,r x X,norm_pow,norm_pow]
  have y : ‖g x‖ + ‖g w‖ ≤ 3*C := by
    linarith only [P,E,a,norm_sub_norm_le (g x) (g w),dist_eq_norm (g x) (g w)]
  linarith only [D,mul_le_mul_of_nonneg_left (norm_sub_norm_le (g x) (g w))
      (add_nonneg (norm_nonneg (g x)) (norm_nonneg (g w))),
    mul_le_mul_of_nonneg_right y (norm_nonneg (g x-g w)),
    show 16*C*‖g x-g w‖ ≤ 1 by rwa [← dist_eq_norm]]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
