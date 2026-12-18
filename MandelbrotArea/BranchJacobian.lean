module

public import MandelbrotArea.Furstenberg
public import MandelbrotArea.InverseChart
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
Removing the derivative of an implicit branch

The derivative of x Φ(x,τ(x)) is a quotient of polynomials
evaluated on the branch. The numerator is the Jacobian determinant
of (x Φ, z - x C).
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Diagonal
noncomputable section

open Periods.NeutralCycle

variable {C Φ f : Plane} {τ : ℂ → ℂ}

public theorem Poly.chain (h : Poly f) {x : ℂ} (a : AnalyticAt ℂ τ x) :
    HasDerivAt (fun z ↦ f z (τ z)) (dx f x (τ x)+dy f x (τ x)*deriv τ x) x := by
  have d := (h.analytic x (τ x)).differentiableAt.hasFDerivAt
  have e : dc (uncurry f) (x,τ x) = dx f x (τ x) :=
    (d.comp_hasDerivAt_of_eq x ((hasDerivAt_id' x).prodMk
      (hasDerivAt_const x (τ x))) rfl).unique (h.first _ _)
  have k : dz (uncurry f) (x,τ x) = dy f x (τ x) :=
    (d.comp_hasDerivAt_of_eq (τ x) ((hasDerivAt_const (τ x) x).prodMk
      (hasDerivAt_id' (τ x))) rfl).unique (h.second _ _)
  have t := d.comp_hasDerivAt_of_eq x
    ((hasDerivAt_id' x).prodMk a.differentiableAt.hasDerivAt) rfl
  rw [Periods.NeutralCycle.split,e,k] at t
  simp only [mul_one] at t
  exact t

@[expose] public def jacobian (C Φ : Plane) (x z : ℂ) :=
  pivot C x z * (Φ x z + x * dx Φ x z) + x * dy Φ x z * (C x z + x * dx C x z)

public lemma Poly.jacobian (h : Poly C) (b : Poly Φ) : Poly (jacobian C Φ) :=
  (h.pivot.mul (b.add (X.mul b.partials.1))).add
    ((X.mul b.partials.2).mul (h.add (X.mul h.partials.1)))

namespace Implicit
variable (h : Implicit C τ)
include h

public lemma pivot_ne : ∀ᶠ x in 𝓝 0, pivot C x (τ x) ≠ 0 :=
  (h.polynomial.pivot.along h.regular).continuousAt.eventually_ne (by simp [pivot])

public theorem slope : ∀ᶠ x in 𝓝 0,
    pivot C x (τ x)*deriv τ x = C x (τ x) + x*dx C x (τ x) := by
  filter_upwards [h.fixed.eventually_nhds,h.regular.eventually_analyticAt] with x l a
  have y := ((hasDerivAt_id' x).fun_mul (h.polynomial.chain a)).unique
    (a.differentiableAt.hasDerivAt.congr_of_eventuallyEq (EventuallyEq.symm l))
  unfold pivot
  linear_combination -y

public theorem jac (b : Poly Φ) : ∀ᶠ x in 𝓝 0,
    pivot C x (τ x)*deriv (fun u ↦ u*Φ u (τ u)) x = jacobian C Φ x (τ x) := by
  filter_upwards [h.slope,h.regular.eventually_analyticAt] with x l a
  rw [((hasDerivAt_id' x).fun_mul (b.chain a)).deriv,jacobian,← l]
  ring

end Implicit

end
end MandelbrotArea.Diagonal
