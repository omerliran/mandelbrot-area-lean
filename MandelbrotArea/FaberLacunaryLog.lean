module

public import MandelbrotArea.FaberSymbolVelocity
public import MandelbrotArea.FaberLayersApproximation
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
# The formal logarithmic derivative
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

@[expose] public def speed := atOrigin velocityC

public theorem speed_coeff (k : ℕ) : cf k speed = slope k := by
  rw [speed,atOrigin,coeff_mk,slope_coeff]

public lemma originC : atOrigin (pray 2) = A := by
  apply PowerSeries.ext
  intro i
  rw [atOrigin,coeff_mk,series_coeff,MandelbrotArea.a]
  apply coeff_congr _ i
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z h using (cascade_zero h).symm

public theorem speed_law : speed * A = A - derivative A * X := by
  have e : (fun z ↦ velocityC z * pray 2 z) =ᶠ[𝓝 0]
      (fun z ↦ pray 2 z - z^1*deriv (pray 2) z) := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z u
    rw [velocityC,quotient,reciprocalC,pow_one]
    have h := pray_ne_zero (d:=2) u
    field_simp
  have d : atOrigin (fun z ↦ velocityC z * pray 2 z) = speed * A := by
    rw [speed,← originC]
    exact origin_mul (velocityC_analytic _ (mem_ball_self one_pos)) pray_at
  rw [← d,← originC]
  apply PowerSeries.ext
  intro i
  rw [map_sub,show derivative (atOrigin (pray 2)) * X =
    derivative (atOrigin (pray 2)) * X^1 by rw [pow_one],coeff_mul_X_pow',
    atOrigin,atOrigin,coeff_mk,coeff_mk,coeff_congr e,
    coeff_difference pray_at (show AnalyticAt ℂ (fun z ↦ z^1 * deriv (pray 2) z) 0 from
      (analyticAt_id.pow 1).fun_mul pray_at.deriv),coeff_shift pray_at.deriv]
  cases i with
  | zero => simp
  | succ i => simp [Reversion.diff,coeff_derivative,mul_comm]
end Lacunary
end
end MandelbrotArea.Faber
