module

public import MandelbrotArea.FaberSymbolTail
public import MandelbrotArea.FaberSymbolMonomial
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
# Absolute convergence of the shifted energy formula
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

@[expose] public def contraction (k : ℕ) :=
  coeff quotient k * (-4 * conj (higher (k+1)))

public theorem cut_pairing (F : Finset ℕ) :
    HasSum (paired (cut quotient F)) (∑ k ∈ F, contraction k) := by
  have e := hasSum_sum (s:=F) (a:=contraction)
    (f:=fun k ↦ paired (fun z ↦ z^k*coeff quotient k))
    (fun k _ ↦ monomial_sum (coeff quotient k) k)
  refine e.congr_fun fun i ↦ ?_
  simp only [paired,cut,Finset.mul_sum]
  rw [coeff_fin F (A:=fun k z ↦ pray 2 z * (z^k*coeff quotient k)) (fun k _ ↦
    pray_at.fun_mul ((analyticAt_id.pow k).fun_mul analyticAt_const)),Finset.sum_mul]

public theorem contraction_sum : HasSum contraction (dirichlet:ℂ) := by
  have h : Tendsto (fun F : Finset ℕ ↦ ∑ i ∈ F, diskCost quotient i)
      atTop (𝓝 (∑' i, diskCost quotient i)) := quotient_sum.hasSum
  have u := (((h.const_sub (∑' i, diskCost quotient i)).const_mul 4).mul_const dirichlet).sqrt
  rw [sub_self,mul_zero,zero_mul,Real.sqrt_zero] at u
  change Tendsto (fun F : Finset ℕ ↦ ∑ i ∈ F, contraction i) atTop (𝓝 (dirichlet:ℂ))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun _ ↦ _root_.norm_nonneg _) (fun F ↦ ?_))
  rw [norm_sub_rev]
  exact Real.le_sqrt_of_sq_le (error_bound F (cut_pairing F))
end Symbol
end
end MandelbrotArea.Faber
