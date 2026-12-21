module

public import MandelbrotArea.FaberRotation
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
# Polar form of the antiholomorphic derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w a b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

@[expose] public def radial (f : ℂ → ℂ) (x : ℝ × ℝ) :=
  point x * f (point x)
@[expose] public def angular (f : ℂ → ℂ) (x : ℝ × ℝ) :=
  I * turn x.2 * f (point x)

public lemma coord (x : ℝ × ℝ) :
    ∃ P Q : ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt point P x ∧
      HasFDerivAt (fun y : ℝ × ℝ ↦ turn y.2) Q x ∧
      P (1,0) = turn x.2 ∧ P (0,1) = point x * I ∧ Q (0,1) = turn x.2*I := by
  have U := Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_fst
  have V := ((Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_snd).mul_const I).cexp
  refine ⟨_,_,U.fun_mul V,V,?_⟩
  simp [point,turn,ContinuousLinearMap.comp_apply,smul_eq_mul,mul_assoc]

public lemma field (a : DifferentiableAt ℝ f (point x)) :
    fderiv ℝ (radial f) x (1,0) + fderiv ℝ (angular f) x (0,1) =
      (x.1:ℂ)*bar f (point x) := by
  obtain ⟨P,Q,F,G,X,Y,Z⟩ := coord x
  have H := a.hasFDerivAt.comp x F
  rw [show fderiv ℝ (radial f) x = _ from (F.fun_mul H).fderiv,
    show fderiv ℝ (angular f) x = _ from ((G.const_mul I).fun_mul H).fderiv]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,comp_apply,smul_eq_mul,X,Y,Z]
  rw [mul_left_comm I _ I,Complex.I_mul_I,mul_neg_one]
  unfold bar
  have E : ‖turn x.2‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [← scaled_rotation _ x.1 (turn x.2) E]
  unfold point
  ring
end
end MandelbrotArea.Faber
