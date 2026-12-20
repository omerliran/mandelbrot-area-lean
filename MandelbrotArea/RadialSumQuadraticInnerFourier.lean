module

public import MandelbrotArea.RadialSumQuadraticReachChart
public import MandelbrotArea.RadialSumRotationCoefficients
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
# Taylor coefficients as normalized circle averages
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

open Real (circleAverage)

/-- Extraction on any inner circle using unit-circle averages. -/
public theorem inner_fourier (h : AnalyticOnNhd ℂ f (ball 0 1)) (a : 0 ≤ r) (p : r < 1)
    (j : ℕ) : coeff f j * (r:ℂ)^j =
      circleAverage (fun z ↦ f (r*z) * conj (z^j)) 0 1 := by
  refine TracePair.Rotation.fourier (A:=fun i ↦ coeff f i*(r:ℂ)^i)
    (f:=fun z ↦ f (r*z)) ?_ j
  intro z e
  have u : (r:ℂ)*z ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,e,mul_one,Complex.norm_real,Real.norm_of_nonneg a]
    exact p
  refine (Complex.hasSum_taylorSeries_on_ball h.differentiableOn u).congr_fun fun i ↦ ?_
  simp only [coeff,sub_zero,smul_eq_mul,mul_pow]
  ring

public lemma scaled_analytic (h : AnalyticOnNhd ℂ f (ball 0 1)) (a : 0 ≤ r) (p : r < 1) :
    AnalyticOnNhd ℂ (fun z ↦ f (r*z)) (closedBall 0 1) := by
  intro z e
  have t : (r:ℂ)*z ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg a]
    exact (mul_le_of_le_one_right a (mem_closedBall_zero_iff.mp e)).trans_lt p
  exact (h _ t).comp (analyticAt_const.mul analyticAt_id)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
