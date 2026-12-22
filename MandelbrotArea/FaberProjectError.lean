module

public import MandelbrotArea.FaberProjectJoint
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

public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Geometric decay of the full outer error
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
namespace BergmanProjection
open ReciprocalRow (series high filtered coeffs factor sectionEnergy)
open Slice
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}


@[expose] public def error (k : ℕ) := MandelbrotArea.F 1 - ∑ j ∈ range k, layer j

public theorem error_sum (k : ℕ) :
    HasSum (fun d ↦ weight d*sectionEnergy (gradient*high^k) (d+1)) (error k) := by
  have a := hasSum_sum (s:=range k) fun i _ ↦ column i
  exact (endpoint.sub a).congr_fun fun d ↦ (tail gradient d k).symm

public theorem one_step (k : ℕ) : error (k+1) ≤ ReciprocalRow.factor * error k := by
  have a := error_sum (k+1)
  have b := (error_sum k).mul_left ReciprocalRow.factor
  rw [← a.tsum_eq,← b.tsum_eq]
  refine a.summable.tsum_le_tsum (fun d ↦ ?_) b.summable
  rw [pow_succ,← mul_assoc,mul_left_comm ReciprocalRow.factor]
  exact mul_le_mul_of_nonneg_left (ReciprocalRow.contraction _ _) (weight_pos _).le

public theorem geometric (k : ℕ) :
    0 ≤ error k ∧ error k ≤ ReciprocalRow.factor^k * MandelbrotArea.F 1 := by
  refine ⟨(error_sum k).nonneg fun i ↦ mul_nonneg (weight_pos _).le
    (ReciprocalRow.positive _ _),?_⟩
  have a := error_sum k
  have b := endpoint.mul_left (ReciprocalRow.factor^k)
  rw [← a.tsum_eq,← b.tsum_eq]
  exact a.summable.tsum_le_tsum (fun i ↦ residual gradient i k) b.summable
end BergmanProjection
end
end MandelbrotArea.Faber
