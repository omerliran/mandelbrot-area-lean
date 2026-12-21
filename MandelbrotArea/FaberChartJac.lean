module

public import MandelbrotArea.FaberChartInterior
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
# Finite Dirichlet energy on every multiplier disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Periods (components attracting exceptional components_cover component_open components_disjoint
  component_sub attracting_open exceptional_measurable all_subset critical_bound)
open Periods.Arc (extended)
open Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments (dirichlet one_to_one)
variable {U V : ↑components}
namespace Pieces
public lemma chart_analytic (h : ∀ z, AnalyticAt ℂ P z) (U : ↑components) :
    AnalyticOnNhd ℂ (P ∘ extended U) (ball 0 1) :=
  fun z e ↦ (h _).comp (dirichlet U z e)

public lemma image (U : ↑components) : extended U '' ball 0 1 = U.val :=
  Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.image U

public lemma jac (U : ↑components) (z : ℂ) (e : z ∈ ball (0:ℂ) 1) :
    HasFDerivWithinAt (extended U) (fderiv ℝ (extended U) z) (ball 0 1) z :=
  ((dirichlet U z e).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt

public lemma chart_finite (h : ∀ z, AnalyticAt ℂ P z) (U : ↑components) :
    Dirichlet (P ∘ extended U) := by
  refine ⟨chart_analytic h U,?_⟩
  have t := (full_finite h).mono_set (component_sub U)
  rw [← image,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_ball (jac U) (one_to_one U)] at t
  apply t.congr_fun _ measurableSet_ball
  intro z e
  have q := (dirichlet U z e).differentiableAt
  dsimp only
  rw [Complex.fderiv_det q,abs_sq,smul_eq_mul,density,density,
    deriv_comp _ (h _).differentiableAt q,norm_mul,mul_pow,mul_comm]
end Pieces
end
end MandelbrotArea.Faber
