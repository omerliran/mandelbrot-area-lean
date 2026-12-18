module

public import MandelbrotArea.LocalCubicTargetAlternative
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
# Nearly constant values and complex derivatives on a progression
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

open Punctures Contacts
variable {α δ ε η : ℝ}

public lemma Flat.iterates (h : Flat c (critical n c) k r B) (b : 1 ≤ B)
    (z : 2*(l:ℝ) ≤ B) :
    2*B*dist (critical (n+l*k) c) (critical n c) ≤ l*r ∧
    B*dist (dyn c (n+l*k)) (dyn c n) ≤ 2*l*‖dyn c n‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.cast_succ] at z ⊢
    have a : 2*(l:ℝ) ≤ B := by linarith only [z]
    have u := one_pos.trans_le b
    obtain ⟨g,d⟩ := ih a
    let i := n+l*k
    have m : critical i c ∈ closedBall (critical n c) r := by
      apply mem_closedBall.mpr
      apply le_of_mul_le_mul_left _ (show 0 < 2*B by positivity)
      unfold i
      linarith only [g,mul_le_mul_of_nonneg_right a h.pos.le,mul_pos u h.pos]
    have j : 2*B*dist (critical (i+k) c) (critical i c) ≤ r := by
      rw [add_comm i,critical_eq,iterate_add_apply,← critical_eq]
      exact h.motion _ m
    rw [Nat.succ_mul,← Nat.add_assoc]
    change 2*B*dist (critical i c) (critical n c) ≤ l*r at g
    change B*dist (dyn c i) (dyn c n) ≤ 2*l*‖dyn c n‖ at d
    have w : dist (dyn c i) (dyn c n) ≤ ‖dyn c n‖ :=
      le_of_mul_le_mul_left (d.trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))) u
    have x : ‖dyn c i‖ ≤ 2*‖dyn c n‖ := by
      have y := dist_triangle (dyn c i) (dyn c n) 0
      rw [dist_zero_right,dist_zero_right] at y
      linarith only [w,y]
    have f : B*dist (dyn c (i+k)) (dyn c i) ≤ ‖dyn c i‖ := by
      rw [dist_eq_norm,chain_rule (show i ≤ i+k by omega),Nat.add_sub_cancel_left,
        ← sub_one_mul,norm_mul,← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) (h.slope _ m)
    change 2*B*dist (critical (i+k) c) (critical n c) ≤ _ ∧ B*dist (dyn c (i+k)) (dyn c n) ≤ _
    constructor
    · linarith only [j,g,mul_le_mul_of_nonneg_left
        (dist_triangle (critical (i+k) c) (critical i c) (critical n c)) u.le]
    linarith only [f,x,d,mul_le_mul_of_nonneg_left (dist_triangle (dyn c (i+k))
      (dyn c i) (dyn c n)) u.le]

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
