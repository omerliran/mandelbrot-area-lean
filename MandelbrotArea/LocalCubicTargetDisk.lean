module

public import MandelbrotArea.LocalCubicTargetTaylor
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
# Simultaneous displacement and derivative bounds
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

/-- Uniform displacement and derivative bounds on a closed disk. -/
public structure Flat (c z : ℂ) (k : ℕ) (r B : ℝ) : Prop where
  time : 0 < k
  pos : 0 < r
  motion : ∀ w ∈ closedBall z r, 2*B*dist ((quad c)^[k] w) w ≤ r
  slope : ∀ w ∈ closedBall z r, B*‖mulAt c w k-1‖ ≤ 1

public lemma flat (b : 1 ≤ B) (p : 0 < r) (q : 0 < k) (v : 8192*B*r ≤ R)
    (t : Backward.Inverse c y x k R) (d : 16*B*‖mulAt c x k-1‖ ≤ 1)
    (e : 8*B*dist x y ≤ r) (l : dist z x ≤ r) : Flat c z k r B := by
  let F := (quad c)^[k]-id
  have U := one_pos.trans_le b
  have H (w : ℂ) (a : dist w x ≤ 3*r) : 2*B*‖F w‖ ≤ r := by
    rw [show F w=(quad c)^[k] w-w by rfl,← dist_eq_norm]
    exact motion_bound b p v t d e a
  have f (w : ℂ) : HasDerivAt F (mulAt c w k-1) w :=
    (state c w k).2.sub (hasDerivAt_id w)
  constructor
  · exact q
  · exact p
  · intro w m
    exact motion_bound b p v t d e (by
      linarith only [p,l,mem_closedBall.mp m,dist_triangle w z x])
  intro w m
  have a : dist w x ≤ 2*r := by linarith only [l,mem_closedBall.mp m,dist_triangle w z x]
  have g : MapsTo F (ball w r) (closedBall (F w) (r/B)) := by
    intro u h
    rw [mem_closedBall,dist_eq_norm,le_div_iff₀ U]
    linarith only [H u (by linarith only [mem_ball.mp h,a,dist_triangle u w x]),
      H w (by linarith only [a,p]),mul_le_mul_of_nonneg_left (norm_sub_le (F u) (F w)) U.le]
  have j := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun u _ ↦ (f u).differentiableAt.differentiableWithinAt) g p
  rw [(f w).deriv,le_div_iff₀ p] at j
  apply le_of_mul_le_mul_right _ p
  linarith only [(le_div_iff₀ U).mp j]

public lemma Flat.at_center (h : Flat c (critical n c) k r B) :
    2*B*dist (critical (n+k) c) (critical n c) ≤ r ∧
    B*dist (dyn c (n+k)) (dyn c n) ≤ ‖dyn c n‖ := by
  have l := mem_closedBall_self (x:=critical n c) h.pos.le
  have f := h.motion _ l
  have e := h.slope _ l
  constructor
  · rw [add_comm n,critical_eq,iterate_add_apply,← critical_eq]
    exact f
  rw [dist_eq_norm,chain_rule (show n ≤ n+k by omega),Nat.add_sub_cancel_left,
    ← sub_one_mul,norm_mul,← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) e

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
