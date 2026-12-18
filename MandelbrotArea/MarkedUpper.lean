module

public import MandelbrotArea.MarkedCollision
public import MandelbrotArea.RouteTransport
public import MandelbrotArea.ShapeVariation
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
# An upper estimate for the regularized phase near the contact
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

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

public lemma budget : 1 ≤ Route.factor 1 2 ∧ Route.factor 1 2 ≤ 10^129 := by
  norm_num [Route.factor,low]

public theorem upper (h : Route.Site c a g n D 1 2) (e : g a = a)
    (b : 2 ≤ D * ‖centerDerivative a n‖) (m : dist x a ≤ D/2)
    (j : 4 * Real.log (Route.factor 1 2 * (8 * D * ‖centerDerivative a n‖)) * dist x a ≤ D) :
    phaseValue x n (g x) ≤ 2 * dist x a * ‖centerDerivative a n‖ := by
  have p := h.pos
  have k := mem_ball_self (x:=a) (by positivity : 0 < 3 * D)
  have u := h.anchor k e
  let F := Rigidity.transport a (16*D) n g
  have z : ‖F a‖ = 8 * D * ‖centerDerivative a n‖ := by
    unfold F
    rw [u.at_base,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg u.pos.le,Complex.norm_two]
    ring
  have t : 1 < Route.factor 1 2 * ‖F a‖ := by
    rw [z]
    exact (show 1 < 8 * D * ‖centerDerivative a n‖ by linarith).trans_le
      (le_mul_of_one_le_left (by positivity) budget.1)
  have y : AnalyticOnNhd ℂ F (ball a D) :=
    u.transport_ana.mono (ball_subset_ball (by linarith))
  have a' (w : ℂ) (v : w ∈ ball a D) : 1 ≤ Route.factor 1 2 * ‖F w‖ :=
    h.disk_floor zero_le_one k e _ ((ball_subset_ball
      (by linarith : D ≤ 8*D)).trans ball_subset_closedBall v)
  have d := Shape.oscillation p (one_pos.trans_le budget.1) y a' t one_pos le_rfl m
    (by rw [z,one_mul];exact j)
  have w : ‖F x‖ ≤ 24*D*‖centerDerivative a n‖ := by
    linarith only [d,norm_sub_norm_le (F x) (F a),z]
  have r : dist x a * ‖F x‖ = 16*D * phaseValue x n (g x) := Route.norm_transfer u x
  apply le_of_mul_le_mul_left _ p
  linarith only [r,mul_le_mul_of_nonneg_left w (dist_nonneg (x:=x) (y:=a)),
    mul_nonneg (mul_nonneg p.le (dist_nonneg (x:=x) (y:=a))) (norm_nonneg (centerDerivative a n))]

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
