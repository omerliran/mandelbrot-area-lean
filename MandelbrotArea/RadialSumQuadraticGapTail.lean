module

public import MandelbrotArea.RadialSumQuadraticGap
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
# Unconditional equivalence up to an absolutely summable difference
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

public theorem finite_gap (h : Envelope U M)
    (t : 0 < q) (S : Finset Turn) (a : ∀ v ∈ S, q < orderOf v.val) :
    (∑ v ∈ S, ‖forcedTerm U v-slopeTerm U v‖) ≤
    M^2*(1/(4*(q:ℝ)^4)+1/(2*(q:ℝ)^2)) + M*(Real.sqrt (offspring U S/π)/(q:ℝ)) := by
  refine (Finset.sum_le_sum fun v _ ↦ slope_gap h v).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (cross_cost U t S a) h.1.le)
  · simpa using denominator_tail (show 0 < 4 by decide) t S a
  · simpa using denominator_tail (show 0 < 2 by decide) t S a

public theorem endpoint_difference (U : ↑components) :
    Summable (fun v ↦ forcedTerm U v-endpointTerm U v) := by
  obtain ⟨M,h⟩ := envelope_exists U
  have t := (discount_sum (by decide : 3 ≤ 6)).summable
  have u := (discount_sum (by decide : 3 ≤ 4)).summable
  exact Summable.of_norm_bounded ((t.add u).mul_left (M^2)) (endpoint_gap h)

public theorem slope_difference (U : ↑components) :
    Summable (fun v ↦ forcedTerm U v-slopeTerm U v) := by
  obtain ⟨M,h⟩ := envelope_exists U
  let D := M^2*(1/(4*((1:ℕ):ℝ)^4)+1/(2*((1:ℕ):ℝ)^2))
  apply Summable.of_norm
  refine summable_of_sum_le (c:=D+M*(Real.sqrt (volume.real attracting/π)/((1:ℕ):ℝ)))
    (fun _ ↦ norm_nonneg _) fun S ↦ ?_
  refine (finite_gap h one_pos S (fun v _ ↦ v.property)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (offspring_le _ _) Real.pi_pos.le))
    (by positivity)) h.1.le)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
