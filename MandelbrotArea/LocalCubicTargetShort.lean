module

public import MandelbrotArea.LocalCubicTargetNeighbor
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
# A short interval can be charged to the visit count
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

public lemma proportion (u : X ≤ 1) (v : X+X^2 ≤ Y) :
    X ≤ (1-X/2)*Y := by
  have t := mul_le_mul_of_nonneg_left v (show 0 ≤ 1-X/2 by linarith only [u])
  linarith only [t,mul_le_mul_of_nonneg_left u (sq_nonneg X)]

public lemma estimate (p : 0 < X) (u : X ≤ 1) :
    (1+X/4)^2*(1-X/2)^2 ≤ 1-X/4 := by
  have g : 0 ≤ (1+X/4)*(1-X/2) := mul_nonneg (by positivity) (by linarith only [u])
  rw [← mul_pow]
  exact (pow_le_of_le_one g (by linarith only [p,sq_nonneg X]) (by decide : (2:ℕ) ≠ 0)).trans
    (by linarith only [sq_nonneg X])

public lemma short_conflict (p : 0 < X) (u : X ≤ 1) (a : 0 ≤ r) (e : 0 < R)
    (d : 16*r < X^2*R) (k : 0 < D) (v : E < (1-X/2)^2*D)
    (g : X/4 * R * D ≤ (1+X/4)^2*(r+X/4*R)*E) : False := by
  have i : X/4 * R < (1+X/4)^2*(1-X/2)^2*(r+X/4*R) := by
    apply lt_of_mul_lt_mul_right _ k.le
    exact (g.trans_lt (mul_lt_mul_of_pos_left v (by positivity))).trans_eq (by ring)
  have t := mul_le_mul_of_nonneg_right (estimate p u) (show 0 ≤ r+X/4*R by positivity)
  linarith only [i,t,d,mul_nonneg p.le a]

namespace Loss
variable (h : Loss c y m n R w)
include h

public lemma long (v : Near c n n k)
    (d : 64*dist (critical k c) (critical n c) < (w n)^2 * R) : m ≤ n-k := by
  by_contra! e
  have b := h.rank.pos n
  have a := h.rank.le n
  have s := h.safe.weaken (show n ≤ n+1 by omega)
  have l := v.1
  have q : 0 < R/4 := by have := h.pos; positivity
  have f := segment_bound s l q (fun i t ↦ by
    have z := h.early i (by omega)
    linarith only [h.close,z,dist_triangle (critical i c) (critical n c) y])
    (show 0 < w n/4 by positivity) (by linarith only [a])
  have T := h.rank_factor l (h.before l d) (proportion a (h.spent l))
  exact short_conflict b a dist_nonneg q (by linarith only [d])
    (norm_pos_iff.mpr (s.weaken l.le).nonzero) T f

end Loss

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
