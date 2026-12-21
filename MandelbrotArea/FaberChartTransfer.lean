module

public import MandelbrotArea.FaberChartJac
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
# Pairing on one component from its multiplier coefficients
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
public theorem chart_pair (h : ∀ z, AnalyticAt ℂ P z) (k : ∀ z, AnalyticAt ℂ Q z)
    (U : ↑components) :
    pairing U.val P Q = pairing (ball (0:ℂ) 1) (P ∘ extended U) (Q ∘ extended U) := by
  rw [pairing,← image,integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_ball (jac U) (one_to_one U),pairing]
  apply setIntegral_congr_fun measurableSet_ball
  intro z e
  have y := (dirichlet U z e).differentiableAt
  simp only [Complex.fderiv_det y,abs_sq,Complex.real_smul,
    deriv_comp z (h _).differentiableAt y,deriv_comp z (k _).differentiableAt y,
    map_mul]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

public lemma chart_energy (h : ∀ z, AnalyticAt ℂ P z) (U : ↑components) :
    (∫ c in U.val, density P c) = ∫ z in ball (0:ℂ) 1, density (P ∘ extended U) z := by
  have e := chart_pair h h U
  rwa [pair_self,pair_self,Complex.ofReal_inj] at e

@[expose] public def inside (P : ℂ → ℂ) (x : ↑components × ℕ) :=
  π*x.2*‖coeff (P ∘ extended x.1) x.2‖^2

public lemma inside_nonneg (P : ℂ → ℂ) (x : ↑components × ℕ) : 0 ≤ inside P x := by
  unfold inside
  positivity

public lemma piece_sum (h : ∀ z, AnalyticAt ℂ P z) (U : ↑components) :
    HasSum (fun j : ℕ ↦ inside P (U,j)) (∫ z in U.val, density P z) := by
  rw [chart_energy h]
  exact (chart_finite h U).real_sum
end Pieces
end
end MandelbrotArea.Faber
