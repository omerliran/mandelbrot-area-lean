module

public import MandelbrotArea.FaberProjectGradient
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
# A uniform geometric error at every finite Taylor section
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


@[expose] public def valueAt (U : PS) (d k : ℕ) :=
  weight d * filtered (U*high^k) (d+1)

public lemma value_nonneg (U : PS) (d k : ℕ) : 0 ≤ valueAt U d k :=
  mul_nonneg (weight_pos _).le (ReciprocalRow.filtered_nonneg _ _)

public theorem tail (U : PS) (d n : ℕ) :
    weight d * sectionEnergy U (d+1) - ∑ k ∈ range n, valueAt U d k =
      weight d * sectionEnergy (U*high^n) (d+1) := by
  simp_rw [valueAt,ReciprocalRow.difference,← Finset.mul_sum]
  rw [Finset.sum_range_sub' (fun k ↦ sectionEnergy (U*high^k) (d+1)),pow_zero,mul_one]
  ring

public lemma residual (U : PS) (d k : ℕ) :
    weight d * sectionEnergy (U*high^k) (d+1) ≤
      ReciprocalRow.factor^k * (weight d * sectionEnergy U (d+1)) := by
  rw [mul_left_comm (ReciprocalRow.factor^k)]
  exact mul_le_mul_of_nonneg_left (ReciprocalRow.power _ _ _) (weight_pos _).le

public theorem sum_order (U : PS) (d : ℕ) :
    HasSum (valueAt U d) (weight d * sectionEnergy U (d+1)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (value_nonneg U d) _).mpr
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one ReciprocalRow.factor_bounds.1
    ReciprocalRow.factor_bounds.2).mul_const (weight d*sectionEnergy U (d+1))
  rw [zero_mul] at t
  have a := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun k ↦ mul_nonneg (weight_pos d).le (ReciprocalRow.positive (U*high^k) (d+1)))
    (residual U d)
  have e := a.const_sub (weight d*sectionEnergy U (d+1))
  rw [sub_zero] at e
  exact e.congr' (Eventually.of_forall fun n ↦ by rw [← tail,sub_sub_cancel])
end BergmanProjection
end
end MandelbrotArea.Faber
