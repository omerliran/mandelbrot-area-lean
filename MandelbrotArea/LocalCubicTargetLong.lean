module

public import MandelbrotArea.LocalCubicTargetShort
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
# The earlier comparison at a long time separation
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
public lemma half (v : Near c n n k) (a : Cost c y m k R w) :
    share (n-k) (n+1) ≤ 1/2 := by
  by_contra! e
  have l := v.1
  have t : 0 < 1-share (n-k) (n+1) := by
    rw [show n-k=n+1-(k+1) by omega,← share_sub (Nat.succ_lt_succ l)]
    exact share_pos (Nat.succ_pos k) (Nat.succ_pos n)
  have g := pow_le_pow_left₀ t.le (show 1-share (n-k) (n+1) ≤ 1/2 by linarith only [e]) 3
  linarith only [h.time_factor l a,(neighbors (h.safe.weaken (by omega)) v).1,
    mul_le_mul_of_nonneg_right g (norm_nonneg (dyn c k))]

public lemma apart (v : k < n) (a : Cost c y m k R w) :
    0 < dist (critical k c) (critical n c) := by
  have t := h.time_factor v a
  rw [show n-k=n+1-(k+1) by omega,← share_sub (Nat.succ_lt_succ v)] at t
  apply dist_pos.mpr
  intro e
  have f := Nat.succ_pos k
  have j := pow_le_one₀ (share_pos f (Nat.succ_pos n)).le
    (share_one f (Nat.succ_le_succ v.le)) (n:=3)
  linarith only [t,equal_segment (h.safe.weaken (by omega)) v e,
    mul_le_mul_of_nonneg_right j (norm_nonneg (dyn c k))]

public lemma second (v : i < n-k) (l : m ≤ n-k) (a : share (n-k) (n+1) ≤ 1/2)
    (d : 16*dist (critical i c) (critical n c) ≤ share m (n-k)^3 * R) :
    share m (n-k)^3 * (w n)^2 * R ≤ 4096*‖y‖^2*‖dyn c i‖ := by
  have t := h.start.trans_le l
  have b := share_one h.start l
  have u := share_pos h.start t
  have o : i < n := by omega
  have j := h.rank.anti o.le
  have z := share_anti m (Nat.succ_pos i) (show i+1 ≤ n-k by omega)
  have p := pow_le_one₀ u.le b (n:=3)
  have S : share m (n+1) ≤ share m (n-k)/2 := by
    have r := mul_le_mul_of_nonneg_left a u.le
    rw [share_mul _ _ t] at r
    linarith only [r]
  have g : share m (n-k)^3 ≤ share m (n-k) :=
    pow_le_of_le_one u.le b (by decide)
  have L : m ≤ i+1 := le_of_not_gt fun e ↦ by
    linarith only [h.early i e,h.close,d,mul_le_mul_of_nonneg_right p h.pos.le,
      h.pos,dist_triangle (critical i c) (critical n c) y]
  have f : Inside c y m i R w := by
    have q := h.inside
    unfold Inside at q ⊢
    linarith only [q,d,dist_triangle (critical i c) (critical n c) y,
      mul_le_mul_of_nonneg_right S h.pos.le,mul_le_mul_of_nonneg_right z h.pos.le,
      mul_le_mul_of_nonneg_right j h.pos.le,mul_le_mul_of_nonneg_right g h.pos.le,
      mul_pos u h.pos]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ u.le z 3) (pow_le_pow_left₀ (h.rank.pos n).le j 2)
      (sq_nonneg _) (pow_nonneg (u.trans_le z).le 3)) h.pos.le).trans (h.earlier i o L f)

end Loss

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
