module

public import MandelbrotArea.ReturnDefect
public import MandelbrotArea.FullBranch
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The parameter curvature at every center

Write J(c) for twice the product of the critical return and the
dynamical derivative. For the local inverse multiplier g the first two
derivatives of J after composition with g are 1 and −1. This transfers
Bieberbach's universal constant to the entire return polynomial.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

variable (b : Branch a n r)

public lemma marked_derivative : 2 * dyn a n * deriv b.p 0 = 1 := by
  have d := cycle_path b.center b.marked (b.analytic _ (mem_ball_self b.pos)).differentiableAt.hasDerivAt
    (b.cycle _ (mem_ball_self b.pos)).differentiableAt.hasDerivAt n
  have f : (fun t ↦ cycleSystem n (b.g t,b.p t)) =ᶠ[𝓝 0] (fun t ↦ ((0:ℂ),t)) :=
    mem_of_superset (ball_mem_nhds _ b.pos) b.equation
  have h : HasDerivAt (fun t : ℂ ↦ ((0:ℂ),t)) (0,1) 0 := (hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ))
  exact congrArg Prod.snd (d.unique (h.congr_of_eventuallyEq f))

public theorem universal : deriv (deriv (J n ∘ b.g)) 0 = -1 := by
  have m : (0:ℂ) ∈ ball 0 r := mem_ball_self b.pos
  have p := b.cycle _ m
  have j := aux_analytic (b.analytic _ m) p n
  have d : J n ∘ b.g =ᶠ[𝓝 0] fun w ↦ w - b.p w ^ 2 * aux n (b.g w) (b.p w) := by
    filter_upwards [ball_mem_nhds _ b.pos] with w hw
    exact defect _ _ _ (b.equation _ hw)
  rw [defect_second p j b.marked d,b.center,b.marked,at_zero]
  linear_combination -congrArg (fun x : ℂ ↦ x^2) (marked_derivative b)

public theorem identity (e : critical n a = 0) :
    deriv (deriv (J n)) a / centerDerivative a n ^ 2 = -1 - deriv (deriv b.g) 0 / deriv b.g 0 := by
  have m := b.derivative
  have x := universal b
  rw [Univalent.second_comp (analytic _ _) (b.analytic _ (mem_ball_self b.pos)),b.center,first e] at x
  rw [eq_inv_of_mul_eq_one_right m] at x ⊢
  rw [inv_pow,← div_eq_mul_inv] at x
  rw [div_inv_eq_mul,mul_comm (deriv (deriv b.g) 0)]
  exact eq_sub_of_add_eq x

public theorem parameter_le (e : critical n a = 0) (u : ∀ i < n, critical i a ≠ 0) :
    ‖deriv (deriv (J n)) a / centerDerivative a n ^ 2 + 1‖ ≤ 4 := by
  obtain ⟨v⟩ := full_branch e u
  rw [identity v e,show ∀ z : ℂ, -1 - z + 1 = -z by intro z; ring,norm_neg]
  exact Univalent.bieberbach_ratio v.analytic v.injective

end
end MandelbrotArea.Periods.ReturnJet
