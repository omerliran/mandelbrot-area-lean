module

public import MandelbrotArea.RadialSumQuadraticMoment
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
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
# Fourth-order decay after subtracting one moment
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

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

/-- Error left after removing the leading profile moment from the
difference of center and endpoint terms. -/
@[expose] public def momentError (U : ↑components) (v : Turn) :=
  endpointTerm U v-slopeTerm U v-contactMoment (response U v)

public theorem moment_exact (U : ↑components) (v : Turn) :
    momentError U v = 2*(coeff (extended (target (U,v))) 2 -
      predicted U v (parentBranch U v) 2)*conj (velocity (target (U,v)) 1) := by
  rw [momentError,moment_chart,endpointTerm,slopeTerm,higherSlope,chart_deriv,coeff]
  norm_num [iteratedDeriv_succ,iteratedDeriv_zero]
  ring

public theorem moment_discrepancy (g : BoundedCollar U δ M) (d : 32*ratio v ≤ δ) :
    ‖momentError U v‖ ≤ 640*M^2*discount 6 v := by
  have m := g.positive
  have t := ratio_positive v
  have l := discrepancy (branch_contact U v) g (show 0 < 2 by decide)
    (by push_cast; linarith only [d])
  rw [moment_exact,norm_mul,norm_mul,Complex.norm_two,Complex.norm_conj,child_speed]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num))
    (mul_le_mul_of_nonneg_left (g.speed v) t.le) (by positivity) (by positivity)).trans_eq ?_
  rw [show (6:ℕ)=2*3 by decide,← ratio_power]
  push_cast
  ring

public theorem moment_tail (g : BoundedCollar U δ M) (t : 0 < q)
    (d : 32 ≤ δ*q^2) (S : Finset Turn) (b : ∀ v ∈ S, q < orderOf v.val) :
    (∑ v ∈ S, ‖momentError U v‖) ≤ 160*M^2/(q:ℝ)^4 := by
  refine (Finset.sum_le_sum fun v e ↦ moment_discrepancy (v:=v) g ?_).trans ?_
  · have k := order_window t (b v e) (show 16*((2:ℕ):ℝ) ≤ δ*q^2 by
      push_cast; linarith only [d]) le_rfl
    push_cast at k
    linarith only [k]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (denominator_tail (show 0 < 4 by decide) t S b)
    (show 0 ≤ 640*M^2 by positivity)).trans_eq ?_
  norm_num
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
