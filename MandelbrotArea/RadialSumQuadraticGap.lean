module

public import MandelbrotArea.RadialSumQuadraticEndpoint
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
# Absolute error of the contact term for each child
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

public lemma endpoint_gap (y : Envelope U M) (v : Turn) :
    ‖forcedTerm U v-endpointTerm U v‖ ≤ M^2*(discount 6 v+discount 4 v) := by
  have a : 0 ≤ discount 4 v := by unfold discount; positivity
  have b : 0 ≤ discount 6 v := by unfold discount; positivity
  have t := y.2 v
  rw [endpoint_identity]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg b,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_add,mul_comm (M^2),
    mul_comm (M^2)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (by
      rw [sq]; exact mul_le_mul t.2 t.1 (norm_nonneg _) y.1.le) b)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) t.1 _) a)

public theorem slope_gap (y : Envelope U M) (v : Turn) :
    ‖forcedTerm U v-slopeTerm U v‖ ≤ M^2*(discount 6 v+discount 4 v) +
    M*(ratio v*‖(chart (target (U,v))).2‖) := by
  have h : slopeTerm U v = endpointTerm U v -
      (chart (target (U,v))).2 * conj (velocity (target (U,v)) 1) := by
    rw [slopeTerm,higherSlope,sub_mul,endpointTerm]
  rw [h,sub_sub_eq_add_sub,add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add (endpoint_gap y v) ?_)
  rw [norm_mul,Complex.norm_conj,child_speed]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (y.2 v).1 (ratio_positive v).le) (norm_nonneg _)).trans_eq ?_
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
