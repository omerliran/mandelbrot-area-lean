module

public import MandelbrotArea.FaberSelf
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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Analytic linear combinations of finite energy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
@[expose] public def mix (u v : ℂ → ℂ) (a : ℂ) (z : ℂ) := u z + a*v z

public lemma mix_deriv (h : AnalyticAt ℂ u z) (k : AnalyticAt ℂ v z) (a : ℂ) :
    deriv (mix u v a) z = deriv u z + a*deriv v z :=
  (h.differentiableAt.hasDerivAt.add (k.differentiableAt.hasDerivAt.const_mul a)).deriv

public lemma mix_coeff (h : AnalyticAt ℂ u 0) (k : AnalyticAt ℂ v 0) (a : ℂ) (j : ℕ) :
    coeff (mix u v a) j = coeff u j + a*coeff v j := by
  unfold mix
  rw [coeff_add h (analyticAt_const.fun_mul k),coefficient_scale k]

public lemma Dirichlet.mix (h : Dirichlet u) (k : Dirichlet v) (a : ℂ) :
    Dirichlet (Faber.mix u v a) := by
  have A : AnalyticOnNhd ℂ (Faber.mix u v a) (ball 0 1) :=
    fun z e ↦ (h.analytic z e).add (analyticAt_const.mul (k.analytic z e))
  refine ⟨A,?_⟩
  have F := (h.finite.const_mul (2:ℝ)).add (k.finite.const_mul (2*‖a‖^2))
  apply F.mono' ((density_cont A).aestronglyMeasurable measurableSet_ball)
  filter_upwards [ae_restrict_mem measurableSet_ball] with z e
  change ‖density _ z‖ ≤ 2*density u z + 2*‖a‖^2*density v z
  unfold density
  rw [mix_deriv (h.analytic _ e) (k.analytic _ e),Real.norm_of_nonneg (sq_nonneg _)]
  have y := norm_add_le (deriv u z) (a*deriv v z)
  rw [norm_mul] at y
  exact (pow_le_pow_left₀ (norm_nonneg _) y 2).trans (by
    nlinarith only [sq_nonneg (‖deriv u z‖-‖a‖*‖deriv v z‖)])
end
end MandelbrotArea.Faber
