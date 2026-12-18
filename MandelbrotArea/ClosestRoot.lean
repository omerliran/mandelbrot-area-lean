module

public import MandelbrotArea.RoutedMotion
public import MandelbrotArea.ShapeQuadratic
public import MandelbrotArea.DerivativeCoverage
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
The closest preimage at a deep return exists and is unique on an explicit disk.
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

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

open Schottky
variable {T : ℝ}

public structure Depth (x : ℂ) (n : ℕ) (T : ℝ) : Prop where
  scale : 1 ≤ T
  low : 2 * ‖dyn x (n+1)‖ < T
  high : ∀ i < n, 1000*T ≤ ‖critical i x‖ * ‖dyn x n‖

@[expose] public def radius (x : ℂ) (n : ℕ) (T : ℝ) := T / ‖dyn x n‖^2

namespace Depth
variable (h : Depth x n T)
include h

public lemma pos : 0 < T := lt_of_lt_of_le zero_lt_one h.scale

public lemma free (i : ℕ) (w : i < n) : critical i x ≠ 0 := by
  intro y
  have s := h.high _ w
  rw [y,norm_zero,zero_mul] at s
  linarith only [s,h.scale]

public lemma nonzero : 0 < ‖dyn x n‖ := norm_pos_iff.mpr (dyn_before_return h.free)

public lemma small (v : 0 < n) : ‖x‖ ≤ 3 := by
  by_contra! y
  have u := mul_le_mul_of_nonneg_right (far (by linarith : 2 ≤ ‖x‖) n)
    (norm_nonneg (dyn x n))
  have e := h.low
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at e
  have t : 1000*T ≤ ‖x‖ * ‖dyn x n‖ := h.high 0 v
  linarith only [e,u,t,h.scale]

public lemma landing : DeepLanding x n (radius x n T) (T/‖dyn x n‖) :=
  Punctures.Shape.landing h.nonzero h.pos (by linarith only [h.low,h.scale]) h.high

public lemma inj : InjOn ((quad x)^[n]) (ball x (radius x n T)) :=
  (h.landing.injective le_rfl).mono (ball_subset_ball (by linarith only [h.landing.radius]))

public lemma root_exists : ∃ y ∈ ball x (radius x n T), (quad x)^[n] y = 0 := by
  apply koebe_quarter' ((iterate_entire x n).mono (subset_univ _)) h.inj
  rw [mem_ball,dist_zero_left,← critical_eq,(state _ _ _).2.deriv]
  change ‖critical n x‖ < radius x n T * ‖dyn x n‖ / 4
  have e := h.low
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at e
  rw [h.landing.size,lt_div_iff₀ (by norm_num : (0:ℝ) < 4),lt_div_iff₀ h.nonzero]
  linarith only [e]

public lemma gaps (o : y ∈ ball x (radius x n T)) (u : i < n) :
    2 * ‖x - y‖ < ‖y - (quad x)^[i+1] y‖ := by
  let B := T/‖dyn x n‖
  have p : radius x n T ≤ B^2 := by
    unfold B radius
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith only [h.scale]) (sq_nonneg _)
  have m : 500*B ≤ ‖(quad x)^[i] y‖ := h.landing.prior u (ball_subset_closedBall o)
  have d := mem_ball.mp o
  rw [dist_comm,dist_eq_norm] at d
  rw [iterate_succ_apply',quad]
  have v := norm_sub_norm_le (((quad x)^[i] y)^2) (y-x)
  rw [norm_pow,← neg_sub x, norm_neg] at v
  have b : 0 < B := h.landing.width
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ 500*B) m 2
  rw [norm_sub_rev y,add_sub_assoc]
  rw [sub_neg_eq_add] at v
  linarith only [p,d,e,v,norm_nonneg (x-y)]

end Depth

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
