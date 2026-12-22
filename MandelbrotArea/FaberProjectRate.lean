module

public import MandelbrotArea.FaberProjectError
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
# The full remainder is little-o of its geometric majorant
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


@[expose] public def innerTail (k : ℕ) :=
  ∑' d, weight (d+k) * sectionEnergy gradient (d+k+1)

public lemma tends_zero : Tendsto innerTail atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun d ↦ weight d * sectionEnergy gradient (d+1))

public theorem tail_factor (k : ℕ) : error k ≤ ReciprocalRow.factor^k * innerTail k := by
  have t := (hasSum_nat_add_iff' k).mpr (error_sum k)
  have u : ∑ i ∈ range k, weight i * sectionEnergy (gradient*high^k) (i+1) = 0 :=
    Finset.sum_eq_zero fun i h ↦ by rw [vanishes _ (Finset.mem_range.mp h),mul_zero]
  rw [u,sub_zero] at t
  have a := ((summable_nat_add_iff k).mpr endpoint.summable).mul_left (ReciprocalRow.factor^k)
  rw [← t.tsum_eq,innerTail,← tsum_mul_left]
  exact t.summable.tsum_le_tsum (fun i ↦ residual gradient (i+k) k) a

public theorem rate :
    Tendsto (fun k ↦ error k / ReciprocalRow.factor^k) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tends_zero
  · exact fun k ↦ div_nonneg (geometric k).1 (pow_nonneg ReciprocalRow.factor_bounds.1 k)
  intro k
  change error k / ReciprocalRow.factor^k ≤ innerTail k
  rcases (pow_nonneg ReciprocalRow.factor_bounds.1 k).eq_or_lt with e|p
  · rw [← e,div_zero]
    exact tsum_nonneg fun _ ↦ mul_nonneg (weight_pos _).le (ReciprocalRow.positive _ _)
  rw [div_le_iff₀ p,mul_comm]
  exact tail_factor k
end BergmanProjection
end
end MandelbrotArea.Faber
