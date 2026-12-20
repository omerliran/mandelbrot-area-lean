module

public import MandelbrotArea.RadialSumQuadraticChartAverage
public import MandelbrotArea.RadialSumQuadraticRealFourier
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
# Uniform control of all positive transition modes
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

public theorem disk_caratheodory (h : AnalyticOnNhd ℂ f (ball 0 1))
    (u : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ (f z).re) (l : 0 < j) :
    ‖coeff f j‖ ≤ 2*(f 0).re := by
  have m : Tendsto (fun r : ℝ ↦ ‖coeff f j‖ * r^j) (𝓝[<] 1) (𝓝 ‖coeff f j‖) := by
    have a : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_pow,mul_one] using
      ((tendsto_const_nhds (x:=‖coeff f j‖)).mul (a.pow j))
  apply le_of_tendsto m
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with r p a
  exact inner_caratheodory h u (le_of_lt a) p l

public theorem transition_coeff (h : Contact U V v.val (orderOf v.val) R) (l : 0 < j) :
    ‖coeff (transition v R) j‖ ≤ 4 := by
  have a := disk_caratheodory (transition_analytic h) (fun _ e ↦ transition_range h e) l
  linarith only [a,transition_start h]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
