module

public import MandelbrotArea.ContactDivision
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
# A bounded disk cannot keep using the same center

Outside the Mandelbrot set the dynamical derivative eventually
exceeds every fixed exponential. A disk around a nonattracting
parameter reaching a given center must include escaping parameters.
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

namespace LocalSize
open scoped ComplexConjugate
variable {a b : ℂ} {δ : ℝ}


public lemma geometric_large (s : z ∉ M) (b : 1 ≤ B) :
    ∀ᶠ n in atTop, B^n < ‖dyn z n‖ := by
  obtain ⟨N,h⟩ := eventually_atTop.mp ((escape_large s).eventually_ge_atTop B)
  have l : z ∉ attracting := fun t ↦ s (all_subset t)
  have v := norm_pos_iff.mpr (no_short_of_out l N).nonzero
  have p := one_pos.trans_le b
  have d (i : ℕ) : B^i * ((2:ℝ)^i * ‖dyn z N‖) ≤ ‖dyn z (N+i)‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc,dyn_succ,norm_mul,norm_mul,Complex.norm_two,pow_succ,pow_succ]
      apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left (h (N+i) (by omega))
        (by norm_num : (0:ℝ) ≤ 2)) ih (by positivity) (by positivity))
      exact le_of_eq (by ring)
  obtain ⟨k,u⟩ := eventually_atTop.mp
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const v).eventually_gt_atTop (B^N))
  filter_upwards [eventually_ge_atTop (N+k)] with n t
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  rw [pow_add,mul_comm]
  exact (mul_lt_mul_of_pos_left (u i (by omega)) (pow_pos p i)).trans_le (d i)

public lemma exterior_near (s : c ∉ attracting) (H : ↑components) :
    ∃ z ∉ M, dist z c < dist c (central H).val := by
  let d := dist c (central H).val
  have p : 0 < d := center_dist_pos s H
  have k : (central H).val ∈ closure (ball c d) := by
    rw [closure_ball _ p.ne',mem_closedBall,dist_comm]
  have v := mem_closure_iff.mp k _ (component_open H.property) (Dirichlet.center_in H)
  by_contra! h
  have t : ball c d ⊆ M := fun z u ↦ by
    by_contra y
    exact (mem_ball.mp u).not_ge (h z y)
  have l := ReturnRatio.component_disk (central H) t
    (by rw [central_spec,inter_comm]; exact v)
  rw [central_spec] at l
  exact outside_component s H (l (mem_ball_self p))

public lemma disk (p : 0 < R) (u : ∀ y ∈ sphere c R, ‖dyn y n‖ ≤ B)
    (k : z ∈ ball c R) : ‖dyn z n‖ ≤ B := by
  have h : AnalyticOnNhd ℂ (fun z ↦ dyn z n) (closure (ball c R)) :=
    fun y _ ↦ dyn_analytic y _
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    h.differentiableOn.diffContOnCl _ (subset_closure k)
  rwa [frontier_ball _ p.ne']

public theorem too_far (s : c ∉ attracting) (H : ↑components) (b : 1 ≤ B) :
    ∀ᶠ n in atTop, ∀ R : ℝ, dist c (central H).val ≤ R →
      ¬∀ z ∈ sphere c R, ‖dyn z n‖ ≤ B^n := by
  obtain ⟨z,h,v⟩ := exterior_near s H
  filter_upwards [geometric_large h b] with n q R y u
  exact q.not_ge (disk ((center_dist_pos s H).trans_le y) u (mem_ball.mpr (v.trans_le y)))

end LocalSize

end
end MandelbrotArea.Periods.Renorm.Visits
