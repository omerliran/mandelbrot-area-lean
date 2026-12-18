module

public import MandelbrotArea.LocalCubicTargetIndex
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
# The two comparisons at the closest earlier point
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

namespace Loss
variable (h : Loss c y m n R w)
include h
public lemma spent (v : k < n) : w n+(w n)^2 ≤ w k :=
  h.rank.step k n v (by linarith only [h.close,h.pos]) h.weak

public lemma before (v : k < n)
    (d : 64*dist (critical k c) (critical n c) < (w n)^2 * R) :
    Cost c y m k R w := by
  have a := mul_le_mul_of_nonneg_right
    (pow_le_one₀ (h.rank.pos n).le (h.rank.le n) (n:=2)) h.pos.le
  have e := dist_triangle (critical k c) (critical n c) y
  refine h.earlier k v (le_of_not_gt fun f ↦ ?_) ?_
  · linarith only [h.close,a,e,d,h.pos,h.early k f]
  have z := h.inside
  unfold Inside at z ⊢
  linarith only [z,e,d,mul_le_mul_of_nonneg_right
    (share_anti m (Nat.succ_pos k) (Nat.succ_le_succ v.le)) h.pos.le,
    mul_le_mul_of_nonneg_right (h.spent v) h.pos.le,
    dist_nonneg (x:=critical k c) (y:=critical n c)]

public lemma time_factor (v : k < n) (a : Cost c y m k R w) :
    ‖dyn c n‖ < (1-share (n-k) (n+1))^3 * ‖dyn c k‖ := by
  rw [show n-k=n+1-(k+1) by omega,← share_sub (Nat.succ_lt_succ v)]
  have p : 0 < k+1 := Nat.succ_pos _
  have z := share_pos h.start p
  have u := share_pos p (Nat.succ_pos n)
  have e := pow_le_pow_left₀ (h.rank.pos n).le (h.rank.anti v.le) 2
  unfold Cost at a
  have g := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (pow_nonneg z.le 3)) h.pos.le
  have d := mul_le_mul_of_nonneg_left (g.trans a) (pow_nonneg u.le 3)
  rw [← mul_assoc,← mul_assoc,← mul_pow,mul_comm (share (k+1) (n+1)),share_mul _ _ p] at d
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*‖y‖^2)
  linarith only [h.small,d]

public lemma rank_factor (v : k < n) (a : Cost c y m k R w)
    (u : w n ≤ b*w k) :
    ‖dyn c n‖ < b^2 * ‖dyn c k‖ := by
  have g := pow_le_pow_left₀ h.xpos.le
    (share_anti m (Nat.succ_pos k) (Nat.succ_le_succ v.le)) 3
  have d := pow_le_pow_left₀ (h.rank.pos n).le u 2
  rw [mul_pow] at d
  have f := mul_le_mul_of_nonneg_right
    (mul_le_mul g d (sq_nonneg _) (pow_nonneg (share_pos h.start (Nat.succ_pos k)).le 3)) h.pos.le
  unfold Cost at a
  have j := mul_le_mul_of_nonneg_left a (sq_nonneg b)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*‖y‖^2)
  linarith only [h.small,f,j]

end Loss

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
