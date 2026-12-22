module

public import MandelbrotArea.FaberEdgeResponse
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
# The reciprocal exterior derivative through every prescribed degree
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
namespace Edge
open Slice
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Hardy Lacunary
open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}
variable {L N u₀ : ℕ} {α β : ℕ → PS}

/-- Finite correction for motion of the parameter. -/
@[expose] public def corrected (n : ℕ) : PS :=
  (corner^2)⁻¹ + ∑ i ∈ range n, half^(i+1)*X^shift i*(flow (i+1))⁻¹

public lemma corrected_exact (n : ℕ) :
    response n = flow n * (orbitEuler 0 * corrected n) := by
  induction n with
  | zero =>
    rw [response_zero,corrected,Finset.sum_range_zero,add_zero,square,mul_left_comm,
      PowerSeries.mul_inv_cancel _ (by rw [flow_one];exact one_ne_zero),mul_one]
  | succ n ih =>
    rw [response_step,ih,← mul_assoc (cascadeSeries n),step,
      corrected,corrected,Finset.sum_range_succ]
    have t := PowerSeries.mul_inv_cancel (flow (n+1)) (by rw [flow_one];exact one_ne_zero)
    linear_combination -half^(n+1)*X^shift n*orbitEuler 0*t

public theorem velocity (n : ℕ) :
    X^shift n ∣ (cascadeSeries 0 - PowerSeries.derivative (cascadeSeries 0)*X) *
      corrected n - 1 := by
  have A : X^shift n ∣ flow n - 1 :=
    X_pow_dvd_iff.mpr fun j h ↦ by rw [map_sub,coefficient_one h,sub_self]
  have D : X^shift n ∣ response n - 1 :=
    X_pow_dvd_iff.mpr fun j h ↦ by rw [map_sub,response_initial h,sub_self]
  rw [corrected_exact] at D
  rw [← speed_law,← orbitEuler_zero]
  convert dvd_sub D (dvd_mul_of_dvd_left A (orbitEuler 0*corrected n)) using 1
  ring
end Edge
end
end MandelbrotArea.Faber
