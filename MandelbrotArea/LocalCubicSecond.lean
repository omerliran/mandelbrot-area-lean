module

public import MandelbrotArea.LocalCubicScale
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
# The nearest visit in the shorter prefix
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y θ : ℝ}
open Rate

namespace Failure
variable (h : Failure c m n R θ)
include h

public lemma short_bound (v : Near c n n k) (w : i < n-k)
    (e : 16*dist (critical i c) (critical n c) ≤ share m (n-k)^3*R) :
    share m (n-k)^3 ≤ 4096*speed c θ i := by
  by_contra! f
  have l := h.length v
  have a := h.start.trans_le l
  have g := share_pos h.start a
  have b := share_one h.start l
  have d := pow_le_one₀ g.le b (n:=3)
  have p := zero (k:=i) (c:=c) (θ:=θ) (by linarith only [f,d])
  have F : dist (critical i c) c ≤ 3*R := by
    linarith only [h.twice,e,dist_triangle (critical i c) (critical n c) c,
      mul_le_mul_of_nonneg_right d h.pos.le,h.pos]
  have T := h.avoid.time p (by linarith only [F,h.pos])
  have z := share_anti m p w.le
  have S : share m n ≤ share m (n-k)/2 := by
    have y := mul_le_mul_of_nonneg_left (h.half v) g.le
    rw [share_mul _ _ a] at y
    linarith only [y]
  have J : share m (n-k)^3 ≤ share m (n-k) := by
    simpa only [pow_one] using (pow_le_pow_of_le_one g.le b (by decide : 1 ≤ 3))
  have Q : Fits c m i R θ := by
    unfold Fits
    linarith only [h.distance,e,dist_triangle (critical i c) (critical n c) c,
      mul_le_mul_of_nonneg_right S h.pos.le,mul_le_mul_of_nonneg_right J h.pos.le,
      mul_le_mul_of_nonneg_right z h.pos.le,mul_le_mul_of_nonneg_right f.le h.pos.le,
      mul_le_mul_of_nonneg_left F ((h.safe.weaken (by omega : i ≤ n)).speed_pos.le),
      mul_pos g h.pos]
  exact f.not_ge ((pow_le_pow_left₀ g.le z 3).trans (h.before i (by omega) T Q))

public lemma radius_bound (v : Near c n n k) (w : i < n-k) :
    dist (critical k c) (critical n c) <
      4 * (dist (critical i c) (critical n c) + dist (critical k c) (critical n c)) *
        share (n-k) n^3 := by
  let r := dist (critical k c) (critical n c)
  let d := dist (critical i c) (critical n c)
  have p : 0 < r := h.distinct v
  have a := h.start.trans_le (h.length v)
  have q := pow_pos (share_pos a h.time) 3
  rcases le_or_gt (16*d) (share m (n-k)^3*R) with t|t
  · have o : i < n := by omega
    have j := Rate.segment_bound h.safe o p (fun x y ↦ v.2 x (by omega)) one_pos le_rfl
    have Y := compare a h.time (h.short_bound v w t) h.bad
    have D : 0 < speed c θ i := (h.safe.weaken o.le).speed_pos
    have u : 0 < 4*(d+r) := by have : 0 ≤ d := dist_nonneg;positivity
    change 1*r*speed c θ i ≤ (1+1)^2*(d+1*r)*speed c θ n at j
    change r < 4*(d+r)*share (n-k) n^3
    apply lt_of_mul_lt_mul_right _ D.le
    linarith only [j,mul_lt_mul_of_pos_left Y u]
  have Z := mul_lt_mul_of_pos_right t q
  rw [mul_right_comm _ R,← mul_pow,share_mul _ _ a] at Z
  change r < 4*(d+r)*share (n-k) n^3
  have V : r ≤ 16*speed c θ n*R := h.tiny v
  linarith only [Z,V,mul_lt_mul_of_pos_right h.bad h.pos,
    mul_nonneg (h.safe.speed_pos.le) h.pos.le,mul_pos p q]

end Failure

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
