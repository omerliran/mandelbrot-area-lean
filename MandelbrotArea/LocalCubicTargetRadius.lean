module

public import MandelbrotArea.LocalCubicTargetLong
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
# An estimate for the closest distance in terms of the shorter prefix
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
public lemma tiny (v : Near c n n k)
    (d : 64*dist (critical k c) (critical n c) < (w n)^2 * R) :
    64*dist (critical k c) (critical n c) < share m (n+1)^3 * R := by
  have p := h.apart v.1 (h.before v.1 d)
  have a := h.pos.trans_le h.radius
  have e := pow_le_one₀ (h.rank.pos n).le (h.rank.le n) (n:=2)
  have q := dist_triangle (critical n c) y 0
  rw [dist_zero_right,dist_zero_right] at q
  have u : ‖critical n c‖ + dist (critical k c) (critical n c) ≤ 4*‖y‖ := by
    linarith only [q,h.close,h.radius,h.pos,d,mul_le_mul_of_nonneg_right e h.pos.le]
  have j := pow_le_pow_left₀ (by positivity) u 2
  linarith only [separate h.safe p v.2,
    mul_le_mul_of_nonneg_right j (norm_nonneg (dyn c n)),h.small,
    mul_le_mul_of_nonneg_left e (mul_nonneg (pow_nonneg h.xpos.le 3) h.pos.le)]

public lemma ratio (v : Near c n n k)
    (d : 64*dist (critical k c) (critical n c) < (w n)^2 * R) (l : i < n-k) :
    dist (critical k c) (critical n c) <
      4*(dist (critical i c) (critical n c)+dist (critical k c) (critical n c)) *
        share (n-k) (n+1)^3 := by
  let r := dist (critical k c) (critical n c)
  let D := dist (critical i c) (critical n c)
  have f := h.before v.1 d
  have p : 0 < r := h.apart v.1 f
  have j := h.long v d
  have t := h.start.trans_le j
  have q := pow_pos (share_pos t (Nat.succ_pos n)) 3
  change r < 4*(D+r)*share (n-k) (n+1)^3
  rcases le_or_gt (16*D) (share m (n-k)^3 * R) with e|e
  · have o : i < n := by omega
    have a := segment_bound (h.safe.weaken (Nat.le_succ n)) o p
      (fun x a ↦ v.2 x (by omega)) one_pos le_rfl
    have b := mul_le_mul_of_nonneg_left (h.second l j (h.half v f) e) q.le
    rw [← mul_assoc,← mul_assoc,← mul_pow,mul_comm (share (n-k) (n+1)),share_mul _ _ t] at b
    have z : ‖dyn c n‖ < share (n-k) (n+1)^3 * ‖dyn c i‖ := by
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*‖y‖^2)
      linarith only [h.small,b]
    have u : 0 < 4*(D+r) := by have : 0 ≤ D := dist_nonneg; positivity
    change 1*r*‖dyn c i‖ ≤ (1+1)^2*(D+1*r)*‖dyn c n‖ at a
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c i))
    linarith only [a,mul_lt_mul_of_pos_left z u]
  have z := mul_lt_mul_of_pos_right e q
  rw [mul_right_comm _ R,← mul_pow,share_mul _ _ t] at z
  have w₀ : 64*r < share m (n+1)^3 * R := h.tiny v d
  linarith only [w₀,z,p,mul_pos p q]

end Loss

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
