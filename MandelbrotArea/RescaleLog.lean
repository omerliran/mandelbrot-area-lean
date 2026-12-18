module

public import MandelbrotArea.RescaleSplit
public import MandelbrotArea.SurgeryHarnack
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
# Uniform control on a disk containing terminal zeros
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Rigidity

/-- Earlier zero exclusion controls the entire last iterate near a root,
even when its terminal root is not unique. -/
public lemma last_cap (s : c ∈ exceptional) (p : 0 < d) (l' : 0 < l)
    (u : ∀ i < l, ∀ z ∈ ball c (10^10*d), (quad c)^[i] z ≠ 0)
    (v : (quad c)^[l] y = 0) (q : dist y c ≤ d) (a : w ∈ ball c (10*d)) :
    ‖(quad c)^[l] w‖ ≤ 10^9 := by
  cases l with
  | zero => omega
  | succ m =>
    have h : ball y (2*10^9*d) ⊆ ball c (10^10*d) :=
      ball_subset_ball' (by linarith only [q,p])
    have b : w ∈ ball y (safe (2*10^9*d)) := by
      rw [mem_ball,safe]
      linarith only [dist_triangle_right w y c,mem_ball.mp a,q,p]
    have t := displaced s v (by positivity : 0 < 2*10^9*d)
      (fun i t z e ↦ u i t z (h e)) b (Nat.lt_succ_self m)
    rw [iterate_succ_apply',quad]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) t 2,
      show ‖c‖ ≤ 2 from critical_bound s.1 0]

public lemma cap_derivative (s : c ∈ exceptional) (p : 0 < d) (l' : 0 < l)
    (u : ∀ i < l, ∀ z ∈ ball c (10^10*d), (quad c)^[i] z ≠ 0)
    (v : (quad c)^[l] y = 0) (q : dist y c ≤ d) (a : w ∈ ball c (8*d)) :
    ‖deriv ((quad c)^[l]) w‖ < 10^10/d := by
  have h : ball w d ⊆ ball c (10*d) :=
    ball_subset_ball' (by linarith only [mem_ball.mp a,p])
  have b := last_cap s p l' u v q (h (mem_ball_self p))
  have z : MapsTo ((quad c)^[l]) (ball w d) (closedBall ((quad c)^[l] w) (2*10^9)) := by
    intro x e
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [b,last_cap s p l' u v q (h e)])
  exact (Complex.norm_deriv_le_div_of_mapsTo_ball
    ((iterate_entire c l).differentiableOn.mono (subset_univ _)) z p).trans_lt
    ((div_lt_div_iff_of_pos_right p).mpr (by norm_num))

public theorem power_compare (p : 0 < d) (a : dist x c ≤ d)
    (h : AnalyticOnNhd ℂ f (ball c (8*d)))
    (z : ∀ w ∈ ball c (8*d), f w ≠ 0)
    (b : ∀ w ∈ ball c (8*d), ‖f w‖ < 10^10/d) :
    d * ‖f c‖^3 ≤ 10^10 * ‖f x‖^2 := by
  have j : ball x (5*d) ⊆ ball c (8*d) :=
    ball_subset_ball' (by linarith only [a,p])
  have r : c ∈ closedBall x (1/5*(5*d)) := by
    rw [mem_closedBall,dist_comm]; linarith only [a]
  have t := Surgery.Terminal.harnack (by positivity : 0 < 5*d)
    (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num) (h.mono j)
    (fun w m ↦ z w (j m)) (fun w m ↦ b w (j m)) r
  have g := norm_pos_iff.mpr (z c (mem_ball_self (by positivity)))
  have k := norm_pos_iff.mpr (z x (j (mem_ball_self (by positivity))))
  rw [Real.log_div (by positivity) p.ne'] at t
  by_contra! v
  have u := Real.log_lt_log (by positivity) v
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul p.ne' (by positivity),
    Real.log_pow ‖f x‖,Real.log_pow ‖f c‖] at u
  rw [Real.log_pow (10:ℝ)] at t u
  norm_num at t u
  linarith only [t,u]

public theorem last_derivative (s : c ∈ exceptional) (p : 0 < d) (l' : 0 < l)
    (u : ∀ i < l, ∀ z ∈ ball c (10^10*d), (quad c)^[i] z ≠ 0)
    (v : (quad c)^[l] y = 0) (q : dist y c ≤ d) (a : dist x c ≤ d) :
    d * ‖dyn c l‖^3 ≤ 10^10 * ‖deriv ((quad c)^[l]) x‖^2 := by
  have t (w) (m : w ∈ ball c (8*d)) : deriv ((quad c)^[l]) w ≠ 0 := by
    rw [(state c w l).2.deriv]
    exact unramified (fun i e ↦ u i e w (ball_subset_ball (by linarith only [p]) m))
  have g := power_compare p a ((iterate_entire c l).deriv.mono (subset_univ _))
    t (fun w m ↦ cap_derivative s p l' u v q m)
  rw [(state c c l).2.deriv] at g
  exact g

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
