module

public import MandelbrotArea.LocalCubicFailure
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
# Derivative comparison at the nearest earlier visit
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

public lemma tiny (v : Near c n n k) :
    dist (critical k c) (critical n c) ≤ 16*speed c θ n*R := by
  linarith only [(Rate.neighbors h.safe v).2.2,
    mul_le_mul_of_nonneg_left h.twice (h.safe.speed_pos.le)]

public lemma neighbor_fits (v : Near c n n k) : Fits c m k R θ := by
  have q := h.first_time v
  have t := room h.start (h.start.trans_le q) q (h.length v)
  obtain ⟨a,b,_⟩ := Rate.neighbors h.safe v
  have y : dist (critical k c) c ≤ 4*R := by linarith only [b,h.twice]
  have w : speed c θ k * dist (critical k c) c ≤ 32*speed c θ n * R := by
    have f := mul_le_mul a y dist_nonneg (mul_nonneg (by norm_num) h.safe.speed_pos.le)
    linarith only [f]
  unfold Fits
  linarith only [w,h.tiny v,dist_triangle (critical k c) (critical n c) c,h.distance,
    mul_le_mul_of_nonneg_right t h.pos.le,mul_le_mul_of_nonneg_right h.bad.le h.pos.le,
    mul_nonneg (h.safe.speed_pos.le) h.pos.le]

public lemma factor (v : Near c n n k) :
    speed c θ n < (1-share (n-k) n)^3 * speed c θ k := by
  have u := h.first_time v
  rw [← share_sub v.1]
  exact compare (h.start.trans_le u) h.time (h.before k v.1 u (h.neighbor_fits v)) h.bad

public lemma half (v : Near c n n k) : share (n-k) n ≤ 1/2 := by
  by_contra! u
  have a : 0 < 1-share (n-k) n := by
    rw [← share_sub v.1]
    exact share_pos (h.start.trans_le (h.first_time v)) h.time
  have Y := pow_le_pow_left₀ a.le
    (show 1-share (n-k) n ≤ 1/2 by linarith only [u]) 3
  linarith only [h.factor v,(Rate.neighbors h.safe v).1,
    mul_le_mul_of_nonneg_right Y ((h.safe.weaken v.1.le).speed_pos.le)]

public lemma distinct (v : Near c n n k) :
    0 < dist (critical k c) (critical n c) := by
  have t := h.factor v
  rw [← share_sub v.1] at t
  apply dist_pos.mpr
  intro e
  have Z := h.start.trans_le (h.first_time v)
  have W := pow_le_one₀ (share_pos Z h.time).le (share_one Z v.1.le) (n:=3)
  linarith only [t,Rate.equal_segment h.safe v.1 e,
    mul_le_mul_of_nonneg_right W ((h.safe.weaken v.1.le).speed_pos.le)]

end Failure

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
