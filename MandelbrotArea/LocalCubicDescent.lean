module

public import MandelbrotArea.LocalCubicSecond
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
# Two nearest visits rule out a first local derivative failure
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y θ : ℝ}
open Rate

public theorem Failure.impossible (h : Failure c m n R θ) : False := by
  obtain ⟨k,v⟩ := nearest c n h.time
  obtain ⟨i,w⟩ := nearest c n (Nat.sub_pos_of_lt v.1)
  let d := dist (critical i c) (critical n c)
  let r := dist (critical k c) (critical n c)
  let b := share (n-k) n
  have u : 0 < b := share_pos (Nat.sub_pos_of_lt v.1) h.time
  have g : 0 < d := (h.distinct v).trans_le (v.2 _ (w.1.trans_le (Nat.sub_le _ _)))
  have a : b ≤ 1/2 := h.half v
  have e := Rate.segment_bound h.safe v.1 g w.2 u (by linarith only [a])
  have Y := h.factor v
  apply cubic_conflict u a g.le (h.radius_bound v w.1)
  have D : 0 < speed c θ k := (h.safe.weaken v.1.le).speed_pos
  have j : 0 < (1+b)^2*(r+b*d) := by
    have : 0 < r := h.distinct v
    positivity
  apply lt_of_mul_lt_mul_right _ D.le
  exact (e.trans_lt (mul_lt_mul_of_pos_left Y j)).trans_eq (by ring)

namespace Rate

/-- The two corrections in Fits allow the inductive step at *all*
positive times after the prefix. -/
public theorem corrected (s : Safe c n θ) (v : Prefix c m R) (p : 0 < R) (u : 0 < m)
    (l : m ≤ n) (w : Fits c m n R θ) : share m n ^ 3 ≤ 4096*speed c θ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! b
    exact Failure.impossible (θ:=θ) (c:=c) (m:=m) (n:=n) (R:=R)
      ⟨s,v,p,u,l,w,b,fun i a ↦ ih i a (s.weaken a.le)⟩

public theorem lower (s : Safe c n θ) (v : Prefix c m R) (p : 0 < R) (u : 0 < m)
    (t : 0 < n) (w : dist (critical n c) c ≤ R) :
    share m n ^ 3 ≤ 4096*speed c θ n := by
  have l := v.time t (by linarith only [w,p])
  by_contra! b
  have a := share_pos u t
  have Y : share m n^3 ≤ share m n := by
    simpa only [pow_one] using pow_le_pow_of_le_one a.le (share_one u l) (by decide : 1 ≤ 3)
  apply b.not_ge
  apply corrected s v p u l
  unfold Fits
  linarith only [w,mul_le_mul_of_nonneg_left w (s.speed_pos.le),
    mul_le_mul_of_nonneg_right Y p.le,mul_lt_mul_of_pos_right b p,
    mul_nonneg (s.speed_pos.le) p.le]

end Rate

public theorem corrected (s : NoShort c n) (v : Prefix c m R) (p : 0 < R) (u : 0 < m)
    (l : m ≤ n) (w : Fits c m n R) : share m n ^ 3 ≤ 4096*‖dyn c n‖ := by
  simpa only [speed_one] using Rate.corrected (safe_one s) v p u l w

public theorem lower (s : NoShort c n) (v : Prefix c m R) (p : 0 < R) (u : 0 < m)
    (t : 0 < n) (w : dist (critical n c) c ≤ R) :
    share m n ^ 3 ≤ 4096*‖dyn c n‖ := by
  simpa only [speed_one] using Rate.lower (safe_one s) v p u t w

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
