module

public import MandelbrotArea.RadialSumQuadraticGlobal
public import MandelbrotArea.RadialSumQuadraticCap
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
# Each satellite correction from the higher modes and a constrained contact term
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

variable {v : Turn}

/-- Change in total propagated area when the derivative at one
and its slope are changed by the specified pair. -/
@[expose] public def adjustment (u e : Pair) :=
  π*(value (u.1+e.1-e.2,u.2+e.2)-value u)

public lemma adjustment_self (u : Pair) : adjustment u 0 = 0 := by
  simp [adjustment]

public lemma adjustment_error (V : ↑components) (u : Pair) :
    adjustment u (error V u) = treeArea V-π*value u := by
  rw [adjustment,← reassemble,mul_sub,treeArea]

public theorem primitive_correction (y : V ≠ first) (h : V ∉ range target) :
    correction V = tail V + adjustment 0
      (-higher V 1,deriv (deriv (extended V)) 1-higherSlope V 1) := by
  rw [← primitive_error h,adjustment_error,correction,difference,ite_eq_right y,forecast_zero h]
  simp [value,mixed]

public theorem satellite_correction (h : Contact U V v.val (orderOf v.val) R) :
    correction V = tail V + adjustment (shift v (chart U))
      (-(ratio v:ℂ)*v.val*higher U v.val - higher V 1,
       ((ratio v:ℂ)*v.val)^2*higherSlope U v.val - higherSlope V 1 +
        deriv (extended U) v.val*((ratio v:ℂ)*v.val*(1+(ratio v:ℂ)-remainder v R 1))) := by
  obtain ⟨S,F⟩ := contact U v
  have e := child_unique h F
  have y : V ≠ first := fun a ↦ first_not_target ⟨(U,v),e.symm.trans a⟩
  rw [← remainder_second h,← satellite_error h,adjustment_error,correction,difference,
    ite_eq_right y,show forecast V = childArea (U,v) by rw [e];exact forecast_edge _]
  rfl

public theorem correction_first : correction first = 0 := by
  simp [correction,difference,tail_main]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
