module

public import MandelbrotArea.RadialSumQuadraticEarlyTotal
public import MandelbrotArea.RadialSumDeformIndex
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
# All positive moments of the combined response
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

public theorem pooled_coeff (U : ↑components) (j : ℕ) :
    HasSum (fun v ↦ coeff (response U v) j) (coeff (pooled U) j) := by
  let r : ℝ := 1/2
  have a : 0 < r := by norm_num [r]
  have b : r < 1 := by norm_num [r]
  let G := fun (f : ℂ → ℂ) (z : ℂ) ↦ f (r*z)*conj (z^j)
  have c (f : ℂ → ℂ) (e : AnalyticOnNhd ℂ f (ball 0 1)) :
      ContinuousOn (G f) (Metric.sphere 0 1) :=
    ((scaled_analytic e a.le b).continuousOn.mono sphere_subset_closedBall).mul
      (show ContinuousOn (fun z : ℂ ↦ conj (z^j)) _ by fun_prop)
  have d (z : ℂ) (e : ‖z‖ = 1) : ‖(r:ℂ)*z‖ = r := by
    rw [norm_mul,e,mul_one,Complex.norm_real,Real.norm_of_nonneg a.le]
  have y : HasSum (fun v ↦ circleAverage (G (response U v)) 0 1)
      (circleAverage (G (pooled U)) 0 1) := by
    refine TracePair.Deform.integrate_series
      ((weight_summable U).mul_left ((1+r)/(1-r)))
      (fun v ↦ c _ (response_analytic U v).2) (c _ (pooled_regular U)) ?_ ?_
    · intro z e
      exact (response_summable U (mem_ball_zero_iff.mpr
        ((d z e).trans_lt b))).hasSum.mul_right _
    intro v z e
    unfold G
    rw [norm_mul,Complex.norm_conj,norm_pow,e,one_pow,mul_one]
    exact response_bound U v (d z e).le b
  have k : (r:ℂ)^j ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr a.ne')
  have t (f : ℂ → ℂ) (h : AnalyticOnNhd ℂ f (ball 0 1)) :
      circleAverage (G f) 0 1/(r:ℂ)^j = coeff f j :=
    (div_eq_iff k).mpr (inner_fourier h a.le b j).symm
  have m := y.div_const ((r:ℂ)^j)
  rw [t _ (pooled_regular U)] at m
  exact m.congr_fun fun v ↦ (t _ (response_analytic U v).2).symm

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
