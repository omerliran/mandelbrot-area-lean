module

public import MandelbrotArea.RadialSumQuadraticCross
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

import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The discarded Taylor slope at the child root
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

variable {M : ℝ}

@[expose] public def slopeProduct (U : ↑components) (v : Turn) :=
  ‖deriv (extended (target (U,v))) 1‖ * ‖higherSlope (target (U,v)) 1‖

public theorem slope_product_le (y : Envelope U M) (v : Turn) :
    slopeProduct U v ≤
      bend U v + M^2*discount 4 v + M * (ratio v*‖(chart (target (U,v))).2‖) := by
  let V := target (U,v)
  have a := child_speed v U
  have d : ‖velocity V 1‖ ≤ ratio v*M :=
    a.trans_le (mul_le_mul_of_nonneg_left (y.2 v).1 (ratio_positive v).le)
  have c : ‖higherSlope V 1‖ ≤
      ‖acceleration V 1‖+‖velocity V 1‖+‖(chart V).2‖ := by
    have k : higherSlope V 1 = acceleration V 1-velocity V 1-(chart V).2 := by
      unfold higherSlope acceleration
      ring
    rw [k]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have m : ‖deriv (extended V) 1‖ = ‖velocity V 1‖ := by simp [velocity]
  change ‖deriv (extended V) 1‖ * ‖higherSlope V 1‖ ≤ _
  rw [m]
  refine (mul_le_mul_of_nonneg_left c (norm_nonneg _)).trans ?_
  rw [mul_add,mul_add,← sq,← ratio_power v 2]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · exact (pow_le_pow_left₀ (norm_nonneg _) d 2).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right d (norm_nonneg _)).trans_eq (by ring)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
