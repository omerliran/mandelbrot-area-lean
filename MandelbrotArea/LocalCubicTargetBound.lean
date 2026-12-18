module

public import MandelbrotArea.LocalCubicTargetRadius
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
# A lower bound localized at a chosen point of the orbit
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

public lemma Loss.impossible (h : Loss c y m n R w) : False := by
  obtain ⟨k,v,d⟩ := h.earlier_hit
  obtain ⟨i,t⟩ := nearest c n (Nat.sub_pos_of_lt v.1)
  let b := share (n-k) (n+1)
  let r := dist (critical k c) (critical n c)
  let D := dist (critical i c) (critical n c)
  have p : 0 < b := share_pos (Nat.sub_pos_of_lt v.1) (Nat.succ_pos n)
  have f := h.before v.1 d
  have u : b ≤ 1/2 := h.half v f
  have g : 0 < r := h.apart v.1 f
  have j : 0 < D := g.trans_le (v.2 i (t.1.trans_le (Nat.sub_le _ _)))
  have a := segment_bound (h.safe.weaken (Nat.le_succ n)) v.1 j t.2 p
    (by linarith only [u])
  apply cubic_conflict p u j.le (h.ratio v d t.1)
  apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c k))
  have z : 0 < (1+b)^2*(r+b*D) := by positivity
  exact (a.trans_lt (mul_lt_mul_of_pos_left (h.time_factor v.1 f) z)).trans_eq (by ring)

public theorem weighted (s : NoShort c (n+1)) (a : Start c y m R)
    (p : 0 < R) (u : R ≤ ‖y‖) (v : 0 < m) (l : m ≤ n+1)
    (t : Weights c y R w) (g : Inside c y m n R w) : Cost c y m n R w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold Cost
    by_contra! d
    exact Loss.impossible (c:=c) (y:=y) (m:=m) (n:=n) (R:=R) (w:=w)
      ⟨s,a,p,u,v,l,t,g,d,fun i e ↦ ih i e (s.weaken (by omega))⟩

public theorem point (s : NoShort c (n+1)) (a : Start c (critical n c) m R)
    (p : 0 < R) (u : R ≤ ‖critical n c‖) (v : 0 < m)
    (t : Weights c (critical n c) R w) :
    share m (n+1)^3 * (w n)^2 * R ≤ 2048*‖critical n c‖*‖dyn c (n+1)‖ := by
  have l : m ≤ n+1 := le_of_not_gt fun e ↦ p.not_ge ((a n e).trans_eq (dist_self _))
  have g : Inside c (critical n c) m n R w := by
    unfold Inside
    rw [dist_self,mul_zero]
    have := t.pos n
    have := share_pos v (Nat.succ_pos n)
    positivity
  rw [Rescaling.critical_step]
  exact (weighted s a p u v l t g).trans_eq (by ring)

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
