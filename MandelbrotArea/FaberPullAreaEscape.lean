module

public import MandelbrotArea.FaberPullClean
public import MandelbrotArea.PeriodicTree
public import MandelbrotArea.DistortionRatio
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Uniform size and derivative bounds for inverse branches
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Susceptibility (tree at_zero)
open Periods.Distortion (ball_area)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


public lemma before (a : c ∈ M) (l : i ≤ n) (b : ‖(quad c)^[n] x‖ ≤ 3) :
    ‖(quad c)^[i] x‖ ≤ 3 := by
  induction n,l using Nat.le_induction with
  | base => exact b
  | succ n _ ih =>
    apply ih
    rw [iterate_succ_apply',quad] at b
    have h := norm_sub_norm_le (((quad c)^[n] x)^2) (-c)
    rw [norm_neg,sub_neg_eq_add,norm_pow] at h
    nlinarith only [b,h,show ‖c‖ ≤ 2 from critical_bound a 0]

public lemma Branch.bound (d : Branch c n w R g) (a : c ∈ M) (q : ‖w‖+R ≤ 3)
    (m : z ∈ ball w R) : ‖g z‖ ≤ 3 := by
  apply before a (Nat.zero_le n)
  rw [d.right z m]
  have h := dist_triangle z w 0
  rw [dist_zero_right,dist_zero_right] at h
  linarith only [h,mem_ball.mp m,q]

public lemma Branch.deriv_upper (d : Branch c n w R g) (a : c ∈ M) (q : ‖w‖+R ≤ 3)
    (p : 0 < R) : ‖deriv g w‖ ≤ 6 / R := by
  have b : closedBall w (R/2) ⊆ ball w R :=
    closedBall_subset_ball (half_lt_self p)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos p)
    (f:=g) (d.analytic.differentiableOn.diffContOnCl_ball b) (fun _ m ↦ d.bound a q (b (sphere_subset_closedBall m)))
  exact h.trans_eq (by ring)
end
end MandelbrotArea.Faber.Pull
