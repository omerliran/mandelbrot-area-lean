module

public import MandelbrotArea.RootChart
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
# Uniform injectivity through the last return

Each intermediate image stays on one side of a line through zero.
The quadratic fold is injective there, independently of the depth.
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
namespace RootChart
variable (h : RootChart c x n R)
include h

public lemma phase_near (l : i < n) (t : z ∈ ball x (R/1000000000)) :
    2 * dist ((quad c)^[i] z) ((quad c)^[i] x) ≤ ‖(quad c)^[i] x‖ := by
  have a := h.pos
  have d : MapsTo ((quad c)^[i]) (ball x (safe R))
      (closedBall ((quad c)^[i] x) (4*‖(quad c)^[i] x‖)) := by
    intro y m
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    linarith only [h.phase_bound l m]
  have b := mem_ball.mp t
  have v := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((iterate_entire c i).differentiableOn.mono (subset_univ _)) d (z:=z)
    (mem_ball.mpr (by unfold safe; linarith))
  rw [div_mul_eq_mul_div,le_div_iff₀ (safe_pos a),safe] at v
  apply le_of_mul_le_mul_right _ a
  linarith only [v,mul_le_mul_of_nonneg_left b.le (norm_nonneg ((quad c)^[i] x)),
    mul_nonneg (norm_nonneg ((quad c)^[i] x)) a.le]

public lemma same_side (l : i < n) (t : z ∈ ball x (R/1000000000))
    (s : y ∈ ball x (R/1000000000)) :
    (quad c)^[i] z ≠ -(quad c)^[i] y := by
  intro e
  have b := h.phase_near l t
  have d := h.phase_near l s
  rw [e,dist_eq_norm,neg_sub_left,norm_neg,add_comm] at b
  rw [dist_eq_norm] at d
  have q := norm_sub_le ((quad c)^[i] y + (quad c)^[i] x)
    ((quad c)^[i] y - (quad c)^[i] x)
  rw [show ∀ a b : ℂ, a+b-(a-b) = 2*b from fun a b ↦ by ring,
    norm_mul,Complex.norm_two] at q
  linarith only [q,b,d,norm_pos_iff.mpr (h.before l)]

public theorem injective (l : i ≤ n) :
    InjOn ((quad c)^[i]) (ball x (R/1000000000)) := by
  induction i with
  | zero => exact injOn_id _
  | succ i ih =>
    intro y u z v e
    rw [iterate_succ_apply',iterate_succ_apply',quad,quad,add_left_inj,
      sq_eq_sq_iff_eq_or_eq_neg] at e
    exact ih (by omega) u v (e.resolve_right (h.same_side l u v))

end RootChart

end
end MandelbrotArea.Periods.Renorm.Visits
