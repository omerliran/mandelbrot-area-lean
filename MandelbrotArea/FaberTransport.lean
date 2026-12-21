module

public import MandelbrotArea.FaberChart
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
# Transport of the exterior integral and definition of a Faber row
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

public theorem transport (a : ∀ z, AnalyticAt ℂ P z) (b : ∀ z, AnalyticAt ℂ Q z) :
    IntegrableOn (bar (chart P Q)) (ball (0:ℂ) 1) ∧
    (∫ z in ball (0:ℂ) 1, bar (chart P Q) z) = -(2 * pairing MandelbrotArea.M P Q) := by
  have y : ∀ z ∈ punctured, HasFDerivWithinAt param (fderiv ℝ param z) punctured z :=
    fun z h ↦ ((param_analytic z h).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have E : EqOn (bar (chart P Q))
      (fun z ↦ |(fderiv ℝ param z).det| • bar (cut P Q) (param z)) punctured :=
    fun _ h ↦ chart_bar a b h
  have e : volume.restrict punctured = volume.restrict (ball (0:ℂ) 1) :=
    Measure.restrict_congr_set (ae_remove _)
  constructor
  · unfold IntegrableOn
    rw [← e]
    apply IntegrableOn.congr_fun _ E.symm punctured_measurable
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      punctured_measurable y param_inj (bar (cut P Q))).mp (cut_finite a b).integrableOn
  rw [← e,← ext_mass a b,← param_image,
    integral_image_eq_integral_abs_det_fderiv_smul volume punctured_measurable y param_inj]
  exact setIntegral_congr_fun punctured_measurable E

/-- A Faber polynomial with pole order d and analytic remainder u. -/
public structure Row (P : ℂ → ℂ) (d : ℕ) (u : ℂ → ℂ) : Prop where
  pos : 0 < d
  entire : ∀ z, AnalyticAt ℂ P z
  analytic : AnalyticOnNhd ℂ u (ball 0 1)
  expand : EqOn (P ∘ param) (singular d u) punctured

public lemma Row.local_eq (H : Row P d u) (h : z ∈ punctured) :
    P ∘ param =ᶠ[𝓝 z] singular d u :=
  H.expand.eventuallyEq_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds h)
end
end MandelbrotArea.Faber
