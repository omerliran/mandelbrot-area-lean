module

public import MandelbrotArea.FaberLacunaryRadical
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
# The inverse radical satisfies a first order equation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Lacunary
open Symbol
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

open PowerSeries
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
variable {U V W G H : PS} {u₀ v₀ : ℕ → PS} {p' q L t' : ℕ}

open Periods.Susceptibility (atOrigin origin_mul)
local notation "A" => cascadeSeries 0

public lemma radical_cancel : radical⁻¹ * radical = 1 :=
  PowerSeries.inv_mul_cancel radical (radical_zero.trans_ne one_ne_zero)

public theorem radical_ode :
    2 * (derivative (radical⁻¹) * (1-X)) = radical⁻¹ := by
  let Q := radical⁻¹
  have e : Q * radical = 1 := radical_cancel
  have h : Q^2 * (1-X) = 1 := by
    rw [← radical_square,← mul_pow,e,one_pow]
  have a := congrArg (fun f : PS ↦ derivative f) h
  simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,map_sub,
    derivative_one,derivative_X,zero_sub,show (2:ℕ)-1=1 by rfl,pow_one,two_smul] at a
  have g : Q * (2 * (derivative Q * (1-X)) - Q) = 0 := by
    linear_combination a
  exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (left_ne_zero_of_mul_eq_one e))

public lemma radical_recurrence (i : ℕ) :
    2 * (cf (i+1) (radical⁻¹) * (i+1:ℂ)) = (2*i+1:ℂ) * cf i (radical⁻¹) := by
  have v : cf i (derivative (radical⁻¹) * X) = (i:ℂ) * cf i (radical⁻¹) := by
    rw [show derivative (radical⁻¹)*X=derivative (radical⁻¹)*X^1 by rw [pow_one]]
    cases i with
    | zero => simp
    | succ i => rw [coeff_mul_X_pow,coeff_derivative,Nat.cast_succ,mul_comm]
  have g := congrArg (PowerSeries.coeff i) radical_ode
  rw [two_mul,mul_sub,mul_one,map_add,map_sub,v,coeff_derivative] at g
  linear_combination g
end Lacunary
end
end MandelbrotArea.Faber
