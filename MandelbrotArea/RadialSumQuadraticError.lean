module

public import MandelbrotArea.RadialSumQuadraticContact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Separate true curvature at contact from the remaining Taylor orders
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

/-- The derivative after removing the first two modes. -/
@[expose] public def higher (U : ↑components) (z : ℂ) :=
  deriv (extended U) z-(chart U).1-(chart U).2*z

@[expose] public def higherSlope (U : ↑components) (z : ℂ) :=
  deriv (deriv (extended U)) z-(chart U).2

public lemma higher_deriv (U : ↑components) (h : ‖z‖ ≤ 1) :
    HasDerivAt (higher U) (higherSlope U z) z := by
  have a := ((at_circle U h).deriv.differentiableAt.hasDerivAt.sub_const
    (chart U).1).fun_sub ((hasDerivAt_id' z).const_mul (chart U).2)
  rw [mul_one] at a
  exact a

/-- Error in the value of the derivative and in its slope at one.
These coordinates recover the entire pair. -/
@[expose] public def error (V : ↑components) (u : Pair) : Pair :=
  ((chart V).1-u.1+((chart V).2-u.2),(chart V).2-u.2)

public lemma reassemble (V : ↑components) (u : Pair) :
    chart V = (u.1+(error V u).1-(error V u).2,u.2+(error V u).2) := by
  apply Prod.ext <;> simp only [error] <;> ring

public theorem primitive_error (h : V ∉ range target) :
    error V 0 = (-higher V 1,deriv (deriv (extended V)) 1-higherSlope V 1) := by
  have a : deriv (extended V) 1 = 0 := of_not_not fun e ↦ h (in_range.mpr e)
  apply Prod.ext <;> simp only [error,higher,higherSlope,a,Prod.fst_zero,Prod.snd_zero] <;> ring

public theorem satellite_error {v : Turn} (h : Contact U V v.val (orderOf v.val) R) :
    error V (shift v (chart U)) =
      (-(ratio v:ℂ)*v.val*higher U v.val - higher V 1,
       ((ratio v:ℂ)*v.val)^2*higherSlope U v.val - higherSlope V 1 +
         deriv (extended U) v.val * deriv (deriv R) 1) := by
  rw [error,higher,higher,higherSlope,higherSlope,first_contact h,second_contact h]
  apply Prod.ext <;> simp only [shift,Complex.ofReal_add,Complex.ofReal_one] <;> ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
