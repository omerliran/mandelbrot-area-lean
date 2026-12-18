module

public import MandelbrotArea.TwinDisk
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A short return and its smaller periodic cycles

If the moving mark is too close to the critical value, the iterate
maps a disk into a much smaller one. Each possible earlier period
has small multiplier on its fixed points in the smaller disk.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity

namespace TwinDisk
variable (u : TwinDisk c x v R j) (d : v ≠ 0)
    (a : v^2+c = x) (h : 100000000000000 * ‖v‖^2 < R)
include u d a h

public lemma trap (b : (quad c)^[j] x = 0) :
    MapsTo ((quad c)^[j+1]) (ball c (safe R/2)) (closedBall c (49*‖v‖^2)) := by
  intro y e
  have p : 0 < R := lt_of_le_of_lt (by positivity) h
  have t : y ∈ ball x (safe R) := by
    have m := dist_triangle y c x
    have l : dist c x = ‖v‖^2 := by rw [dist_comm,dist_eq_norm,← a,add_sub_cancel_right,norm_pow]
    rw [l] at m
    rw [mem_ball,safe] at e ⊢
    linarith only [m,h,p,e]
  have z := u.local_bound p le_rfl d le_rfl
    (by rw [b,norm_zero]; linarith [norm_nonneg v]) t
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) z 2]

public theorem periodic (b : z ∈ closedBall c (49*‖v‖^2)) (l : i ≤ j)
    (e : (quad c)^[i+1] z = z) : ‖mulAt c z (i+1)‖ ≤ 1/2 := by
  have w := norm_pos_iff.mpr d
  have p : 0 < R := lt_of_le_of_lt (by positivity) h
  have m := mem_closedBall.mp b
  have o : ‖(quad c)^[i] z‖ ≤ 7*‖v‖ := by
    rw [← e,iterate_succ_apply',dist_eq_norm,quad,add_sub_cancel_right,norm_pow] at m
    nlinarith only [w,m,norm_nonneg ((quad c)^[i] z)]
  have s : ball z (R/2) ⊆ ball x R := by
    have k := dist_triangle z c x
    rw [dist_comm c x,dist_eq_norm x c,← a,add_sub_cancel_right,norm_pow] at k
    apply ball_subset_ball'
    rw [← a]
    linarith only [h,m,k,p]
  have y : TwinDisk c z v (R/2) j := fun _ r _ t ↦ u _ r _ (s t)
  have f : MapsTo ((quad c)^[i]) (ball z (safe (R/2)))
      (closedBall ((quad c)^[i] z) (104*‖v‖)) := by
    intro t r
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    have g := y.local_bound (half_pos p) l d (by norm_num : (1:ℝ) ≤ 4)
      (by linarith only [o]) r
    linarith only [g,o]
  have k := (le_div_iff₀ (safe_pos (half_pos p))).mp
    (Complex.norm_deriv_le_div_of_mapsTo_ball ((iterate_entire c i).differentiableOn.mono (subset_univ _)) f
      (safe_pos (half_pos p)))
  rw [(state _ _ _).2.deriv,safe] at k
  rw [mulAt,orbit]
  change ‖2 * (orbit c z i).1 * (orbit c z i).2‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_two,(state _ _ _).1]
  apply le_of_mul_le_mul_right _ p
  linarith only [mul_le_mul_of_nonneg_right o (mul_nonneg (norm_nonneg (orbit c z i).2) p.le),
    mul_le_mul_of_nonneg_left k w.le,h,sq_nonneg ‖v‖]

end TwinDisk

end
end MandelbrotArea.Periods.Renorm.Visits
