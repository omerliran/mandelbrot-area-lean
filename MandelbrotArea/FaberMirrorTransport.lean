module

public import MandelbrotArea.FaberMirrorCutoff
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

public import Ray.Multibrot.Tail
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The exterior integral of a pulled-back polynomial pairing
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Mirror
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

public lemma Frame.ext_mass (hG : Frame g) (a : ∀ z, AnalyticAt ℂ P z) (b : ∀ z, AnalyticAt ℂ Q z) :
    (∫ z in (region g)ᶜ, bar (cut P Q) z) = -(2 * pairing (region g) P Q) := by
  have E := integral_add_compl hG.measurable (cut_finite a b)
  have h (z) (y : z ∈ (region g)) :
      bar (cut P Q) z = 2 * (conj (deriv P z)*deriv Q z) := by
    rw [← form_bar (a z) (b z)]
    simp only [bar,(cut_local (P:=P) (Q:=Q) (z:=z) (by linarith [hG.contained y])).fderiv_eq]
  rw [Faber.zero (fun z ↦ cut_cont (a z) (b z)) (by norm_num : (0:ℝ)<10)
      (fun _ ↦ cut_large),setIntegral_congr_fun hG.measurable h,
      integral_const_mul] at E
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

public theorem Frame.transport (hG : Frame g) (a : ∀ z, AnalyticAt ℂ P z) (b : ∀ z, AnalyticAt ℂ Q z) :
    IntegrableOn (bar (chart g P Q)) (ball (0:ℂ) 1) ∧
    (∫ z in ball (0:ℂ) 1, bar (chart g P Q) z) = -(2 * pairing (region g) P Q) := by
  have y : ∀ z ∈ punctured, HasFDerivWithinAt g (fderiv ℝ g z) punctured z :=
    fun z h ↦ ((hG.analytic z h).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have E : EqOn (bar (chart g P Q))
      (fun z ↦ |(fderiv ℝ g z).det| • bar (cut P Q) (g z)) punctured :=
    fun _ h ↦ hG.chart_bar a b h
  have e : volume.restrict punctured = volume.restrict (ball (0:ℂ) 1) :=
    Measure.restrict_congr_set (ae_remove _)
  constructor
  · unfold IntegrableOn
    rw [← e]
    apply IntegrableOn.congr_fun _ E.symm punctured_measurable
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      punctured_measurable y hG.inj (bar (cut P Q))).mp (cut_finite a b).integrableOn
  rw [← e,← hG.ext_mass a b,region,compl_compl,
    integral_image_eq_integral_abs_det_fderiv_smul volume punctured_measurable y hG.inj]
  exact setIntegral_congr_fun punctured_measurable E
end Mirror
end
end MandelbrotArea.Faber
