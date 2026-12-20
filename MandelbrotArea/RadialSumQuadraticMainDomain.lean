module

public import MandelbrotArea.RadialSumQuadraticSlit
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
# Verification of the primary chart hypotheses for every order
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

public theorem main_domain : ChartOn first slit {z | z.re < 1} := by
  refine ⟨Interior.parameter,?_,?_,?_,fun _ h ↦ avoid_slit h⟩
  · exact Interior.parameter_analytic.eqOn_of_preconnected_of_eventuallyEq
      (fun _ h ↦ at_circle first (mem_ball_zero_iff.mp h).le)
      (convex_ball _ _).isPreconnected (mem_ball_self one_pos) main_origin.symm
  · intro z _
    unfold Interior.parameter
    exact analyticAt_id.div_const.sub (analyticAt_id.pow 2).div_const
  intro z a w b t
  have h : (z-w)*(2-(z+w)) = 0 := by
    unfold Interior.parameter at t
    linear_combination 4*t
  rcases mul_eq_zero.mp h with h|h
  · exact sub_eq_zero.mp h
  have y := congrArg Complex.re h
  norm_num at y
  change z.re < 1 at a
  change w.re < 1 at b
  linarith

public theorem main_patch (v : Turn) :
    ChartOn first slit (ball 0 1 ∪ patch (period first) v) := by
  rw [first_period]
  apply main_domain.restrict
  rintro z (h|h)
  · exact (Complex.re_le_norm _).trans_lt (mem_ball_zero_iff.mp h)
  · exact patch_left h

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
