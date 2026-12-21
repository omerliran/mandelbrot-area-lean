module

public import MandelbrotArea.FaberSymbolPair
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

/-!
# Truncation on arbitrary finite sets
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
open Finset (range)
open Block Layers
open Profile
namespace Symbol
open Dynamical Shifts
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

open Periods.RadialSum.LogMean.Gap (coeff_fin)
open Periods.RadialSum.LogMean.Variance (monomial)

@[expose] public def cut (f : ℂ → ℂ) (F : Finset ℕ) (z : ℂ) :=
  ∑ j ∈ F, z^j*coeff f j

public lemma cut_an (f : ℂ → ℂ) (F : Finset ℕ) : AnalyticAt ℂ (cut f F) 0 :=
  Finset.analyticAt_fun_sum _ fun i _ ↦ (analyticAt_id.pow i).fun_mul analyticAt_const

public lemma cut_coeff (f : ℂ → ℂ) (F : Finset ℕ) (i : ℕ) :
    coeff (cut f F) i = if i ∈ F then coeff f i else 0 := by
  unfold cut
  rw [coeff_fin F (fun j _ ↦ (show AnalyticAt ℂ (fun z ↦ z^j*coeff f j) 0 from
      (analyticAt_id.pow j).fun_mul analyticAt_const))]
  simp only [monomial,Finset.sum_ite_eq']

public lemma coeff_difference (a : AnalyticAt ℂ f 0) (b : AnalyticAt ℂ g 0) (i : ℕ) :
    coeff (fun z ↦ f z - g z) i = coeff f i - coeff g i := by
  rw [show (fun z ↦ f z - g z) = (fun z ↦ f z + (-1)*g z) by
    funext z;rw [neg_one_mul,sub_eq_add_neg],
    coeff_add a (analyticAt_const.fun_mul b),Reversion.scale b,neg_one_mul,sub_eq_add_neg]

public lemma cut_cost (a : AnalyticAt ℂ f 0) (F : Finset ℕ) (i : ℕ) :
    diskCost (fun z ↦ f z-cut f F z) i = if i ∈ F then 0 else diskCost f i := by
  rw [diskCost,coeff_difference a (cut_an _ _),cut_coeff]
  split <;> simp [diskCost]
end Symbol
end
end MandelbrotArea.Faber
