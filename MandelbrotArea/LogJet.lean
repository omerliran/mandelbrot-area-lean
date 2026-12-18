module

public import MandelbrotArea.CommonBound
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination


/-!
# First and second derivatives on a disk with a real-part bound
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Cartan
noncomputable section


variable {z w a : ℂ} {r R d t B x M P : ℝ} {f g h F G H : ℂ → ℂ}

open Periods.Renorm.Visits

public lemma cauchy (u : AnalyticOnNhd ℂ f (closedBall 0 R)) (p : 0 < d)
    (y : ‖z‖+d ≤ R) (h : ∀ w ∈ closedBall (0:ℂ) R, ‖f w‖ ≤ M) :
    ‖deriv f z‖ ≤ M/d := by
  have s : closedBall z d ⊆ closedBall (0:ℂ) R :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have t : closure (ball z d) ⊆ closedBall (0:ℂ) R := by rwa [closure_ball _ p.ne']
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p
    (u.mono t).differentiableOn.diffContOnCl
    (fun _ k ↦ h _ (s (sphere_subset_closedBall k)))

public structure Jet (f : ℂ → ℂ) (z : ℂ) (P : ℝ) : Prop where
  first : ‖deriv f z‖ ≤ P
  second : ‖deriv (deriv f) z‖ ≤ P

@[expose] public def jetCost (x : ℝ) := 65536*x^5

public lemma jetCost_one (b : 1 ≤ x) : 1 ≤ jetCost x :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ b)

public theorem jet (u : AnalyticOnNhd ℂ f (ball 0 2)) (v : f 0 = 0)
    (p : 0 < d) (l : d ≤ 1) (o : 1 ≤ x) (t : 1 ≤ d*x)
    (b : ∀ w ∈ closedBall (0:ℂ) (1-d/4), (f w).re ≤ 16*x^2)
    (e : z ∈ closedBall (0:ℂ) (1-d/2)) :
    Jet f z (jetCost x) := by
  have a := one_pos.trans_le o
  have k := mem_closedBall_zero_iff.mp e
  have s : closedBall (0:ℂ) (1-d/4) ⊆ ball 0 2 := closedBall_subset_ball (by linarith)
  have r (w) (m : w ∈ closedBall (0:ℂ) (1-3*d/8)) : ‖f w‖ ≤ 256*x^3 := by
    have y := mem_closedBall_zero_iff.mp m
    have v' : w ∈ ball (0:ℂ) (1-d/4) := mem_ball_zero_iff.mpr (by linarith)
    have j := from_real (show 0 < 1-d/4 by linarith) (show 0 < 16*x^2 by positivity)
      (u.mono (ball_subset_closedBall.trans s)) v (fun _ g ↦ b _ (ball_subset_closedBall g)) v'
    rw [dist_zero_left] at j
    apply j.trans
    rw [div_le_iff₀ (by linarith : 0 < 1-d/4-‖w‖)]
    have g := mul_le_mul_of_nonneg_left (show ‖w‖ ≤ 1 by linarith) (sq_nonneg x)
    linarith only [g,mul_le_mul_of_nonneg_left t (sq_nonneg x),
      mul_le_mul_of_nonneg_left y (show 0 ≤ x^3 by positivity)]
  have j (w) (m : w ∈ closedBall (0:ℂ) (1-7*d/16)) : ‖deriv f w‖ ≤ 4096*x^4 := by
    apply (cauchy (u.mono (closedBall_subset_ball (by linarith))) (show 0 < d/16 by positivity)
      (by linarith only [mem_closedBall_zero_iff.mp m] : ‖w‖+d/16 ≤ 1-3*d/8) r).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ x^3 by positivity)]
  constructor
  · apply (j z (mem_closedBall_zero_iff.mpr (by linarith))).trans
    unfold jetCost
    linarith only [pow_le_pow_right₀ o (by decide : 4 ≤ 5),show 0 ≤ x^4 by positivity]
  apply (cauchy (u.deriv.mono (closedBall_subset_ball (by linarith))) (show 0 < d/16 by positivity)
    (by linarith : ‖z‖+d/16 ≤ 1-7*d/16) j).trans
  rw [div_le_iff₀ (by positivity),jetCost]
  linarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ x^4 by positivity)]

end
end MandelbrotArea.Cartan
