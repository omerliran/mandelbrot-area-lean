module

public import MandelbrotArea.RadialSumQuadraticMomentError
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
# Separating the constant, the pooled moment and the residual series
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

public theorem moment_summable (U : ↑components) : Summable (momentError U) := by
  refine (((slope_difference U).sub (endpoint_difference U)).sub
    (moment_sum U).summable).congr fun v ↦ ?_
  simp only [momentError]
  ring

public theorem corrected_sum (U : ↑components) {A : ℂ}
    (h : HasSum (fun v ↦ forcedTerm U v-endpointTerm U v) A) :
    HasSum (fun v ↦ forcedTerm U v-slopeTerm U v)
      (A+contactMoment (pooled U)+∑' v, momentError U v) := by
  refine ((h.add (moment_sum U)).add (moment_summable U).hasSum).congr_fun fun v ↦ ?_
  unfold momentError
  ring

public theorem main_corrected :
    HasSum (fun v ↦ forcedTerm first v-slopeTerm first v)
      (((3/4*((zeta 5-1)/zeta 6)+(zeta 3-1)/(2*zeta 4):ℝ):ℂ)+
        contactMoment (pooled first)+∑' v, momentError first v) :=
  corrected_sum first main_endpoint

public theorem disk_corrected :
    HasSum (fun v ↦ forcedTerm disk v-slopeTerm disk v)
      (((mass 6/16+mass 4/16:ℝ):ℂ)+
        contactMoment (pooled disk)+∑' v, momentError disk v) :=
  corrected_sum disk disk_endpoint

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
