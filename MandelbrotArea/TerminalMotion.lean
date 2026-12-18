module

public import MandelbrotArea.UniqueOmission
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
# An absolute displacement bound near the terminal vertex

The first scale can be chosen using only the bound for the moving
endpoint and the reciprocal of its clearance.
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
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

public lemma terminal_slow (p : 0 < R) (a : AnalyticOnNhd ℂ f (ball b R))
    (h : ∀ t ∈ ball b (safe R), ‖f t‖ ≤ 12*K^2)
    (l : K^3 ≤ m) (w : dist x b ≤ R*step m) :
    200*K*dist (f x) (f b) ≤ 1 := by
  have v : x ∈ ball b (safe R) := mem_ball.mpr (by
    rw [safe,div_eq_mul_one_div]
    exact w.trans_lt (mul_lt_mul_of_pos_left (step_small _) p))
  have u : MapsTo f (ball b (safe R)) (closedBall (f b) (24*K^2)) := by
    intro z r
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    linarith only [h _ r,h _ (mem_ball_self (safe_pos p))]
  have y := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (a.differentiableOn.mono (safe_sub p)) u v
  rw [div_mul_eq_mul_div,le_div_iff₀ (safe_pos p),safe] at y
  by_cases d : K < 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) dist_nonneg) zero_le_one
  have e := le_of_not_gt d
  have r : 200*K*dist (f x) (f b) ≤ 480000000000*K^3 * step m := by
    apply le_of_mul_le_mul_left _ p
    linarith only [mul_le_mul_of_nonneg_left y e,mul_le_mul_of_nonneg_left w
      (show 0 ≤ K^3 by positivity)]
  refine r.trans ?_
  rw [step,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [l,Nat.cast_nonneg (α:=ℝ) m]

public lemma Frame.terminal (h : Frame S b R) (p : 0 < R)
    (k : 1 ≤ K) (l : K^3 ≤ m) (w : dist x b ≤ R*step m)
    (a : ‖u‖ ≤ K) (y : Y ∈ S) (v : dist u (Y b) ≤ dist u 0) :
    200*K*dist (Y x) (Y b) ≤ 1 := by
  have d : ‖Y b‖ ≤ 2*K := by
    have o := dist_triangle_left (Y b) 0 u
    simp only [dist_zero_right] at o v
    linarith only [o,a,v]
  apply terminal_slow p (h.ana Y y) _ l w
  intro t m
  by_cases r : Y = 0
  · rw [r,Pi.zero_apply,norm_zero]; positivity
  by_cases j : Y = 1
  · simp only [j,Pi.one_apply,norm_one]; nlinarith
  have o := h.omits y r j
  have z := omitted_bound o.ana p o.nz o.ne (by linarith only [k]) d m
  linarith only [z]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
