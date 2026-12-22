module

public import MandelbrotArea.FaberInverseDisk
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
# Uniform square summability of the scalar moments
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
namespace ReciprocalRow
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


public lemma constant_form (n : ℕ) : filtered series (n+1) = 1 := by
  rw [filtered,PowerSeries.mul_inv_cancel _ (origin.trans_ne one_ne_zero),expand]
  have e : ∑ j ∈ range (n+1),
      earlier (range (n+1)) (coeffs 1) j * conj (coeffs 1 j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h : j=0
    · rw [h,earlier_zero,zero_mul]
    simp [coeffs,PowerSeries.coeff_one,h]
  rw [e,Complex.zero_re,mul_zero,add_zero]
  exact unit_energy n

public theorem mean_energy (n : ℕ) : sectionEnergy series (n+1) ≤ π/2 := by
  have h := control series (n+1)
  have t := balance series (n+1)
  rw [constant_form] at t h
  linarith only [t,h]

public theorem mean_squares : Summable (fun i ↦ ‖Slice.mean i‖^2) := by
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c:=π/2) fun d ↦ ?_
  cases d with
  | zero => rw [Finset.sum_range_zero];positivity
  | succ d =>
    simpa only [sectionEnergy,squares,coeffs,series,coeff_mk] using mean_energy d

public lemma series_sum (h : ‖z‖ < 1) :
    Summable fun n ↦ ‖cf n series*z^n‖ := by
  apply convergence (r:=√(π/2)) h
  intro n
  exact Real.le_sqrt_of_sq_le ((individual _ _).trans (mean_energy n))
end ReciprocalRow
end
end MandelbrotArea.Faber
