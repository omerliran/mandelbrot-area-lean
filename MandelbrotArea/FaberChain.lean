module

public import MandelbrotArea.FaberGreen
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
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The antiholomorphic derivative of a pulled back one-form
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

public lemma real_deriv (a : DifferentiableAt ℂ f z) (v : ℂ) :
    fderiv ℝ f z v = v * deriv f z := by
  rw [(a.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

public lemma bar_silent (a : DifferentiableAt ℂ f z) : bar f z = 0 := by
  rw [bar,real_deriv a,real_deriv a,← mul_assoc I I,Complex.I_mul_I]
  ring

public lemma bar_mul (a : DifferentiableAt ℝ f z) (b : DifferentiableAt ℂ g z) :
    bar (fun z ↦ f z*g z) z = g z * bar f z := by
  have e := (a.hasFDerivAt.fun_mul (b.restrictScalars ℝ).hasFDerivAt).fderiv
  unfold bar
  rw [e]
  simp only [add_apply,smul_apply,smul_eq_mul,real_deriv b]
  linear_combination f z * deriv g z * Complex.I_mul_I

public lemma bar_comp (a : DifferentiableAt ℝ f (g z)) (b : DifferentiableAt ℂ g z) :
    bar (f ∘ g) z = conj (deriv g z) * bar f (g z) := by
  rw [bar,(a.hasFDerivAt.comp z (b.restrictScalars ℝ).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,real_deriv b,real_deriv b,
    one_mul,mul_comm I (deriv g z)]
  exact rotation _ _

@[expose] public def pull (g f : ℂ → ℂ) (z : ℂ) := f (g z) * deriv g z

public theorem pull_formula (a : DifferentiableAt ℝ f (g z)) (b : AnalyticAt ℂ g z) :
    bar (pull g f) z = (‖deriv g z‖^2:ℝ) • bar f (g z) := by
  change bar (fun x ↦ (f ∘ g) x * deriv g x) z = _
  rw [bar_mul (a.comp z (b.differentiableAt.restrictScalars ℝ))
    b.deriv.differentiableAt,bar_comp a b.differentiableAt,← mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.real_smul]
end
end MandelbrotArea.Faber
