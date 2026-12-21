module

public import MandelbrotArea.FaberChain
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
# Complex one-forms for derivative products
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

/-- A complex one-form for the Hermitian pairing of two derivatives. -/
@[expose] public def form (f g : ℂ → ℂ) (z : ℂ) := conj (f z)*deriv g z

public lemma conjugate (a : DifferentiableAt ℂ f z) :
    bar (fun x ↦ conj (f x)) z = 2*conj (deriv f z) := by
  have E := (Complex.conjCLE.hasFDerivAt.comp z
    (a.restrictScalars ℝ).hasFDerivAt).fderiv
  change bar (Complex.conjCLE ∘ f) z = _
  rw [bar,E,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    real_deriv a,real_deriv a,one_mul]
  change conj (deriv f z) + I * conj (I * deriv f z) = _
  rw [map_mul,Complex.conj_I,← mul_assoc I, mul_neg,Complex.I_mul_I]
  ring

public lemma form_cont (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ g z) :
    ContDiffAt ℝ 1 (form f g) z :=
  (Complex.conjCLE.contDiff.contDiffAt.comp z
    ((a.contDiffAt (n:=1)).restrict_scalars ℝ)).mul
      ((b.deriv.contDiffAt (n:=1)).restrict_scalars ℝ)

public theorem form_bar (a : AnalyticAt ℂ f z) (b : AnalyticAt ℂ g z) :
    bar (form f g) z = 2 * (conj (deriv f z) * deriv g z) := by
  change bar (fun w ↦ (Complex.conjCLE ∘ f) w * deriv g w) z = _
  rw [bar_mul (Complex.conjCLE.differentiableAt.comp z
    (a.differentiableAt.restrictScalars ℝ)) b.deriv.differentiableAt]
  change deriv g z * bar (fun x ↦ conj (f x)) z = _
  rw [conjugate a.differentiableAt]
  ring

public lemma form_sq (a : AnalyticAt ℂ f z) :
    bar (form f f) z = 2 * (‖deriv f z‖^2:ℝ) := by
  rw [form_bar a a,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]

public lemma pull_form (a : AnalyticAt ℂ g (h z)) (b : AnalyticAt ℂ h z) :
    pull h (form f g) z = form (f ∘ h) (g ∘ h) z := by
  rw [pull,form,form,deriv_comp z a.differentiableAt b.differentiableAt,comp_apply,mul_assoc]
end
end MandelbrotArea.Faber
