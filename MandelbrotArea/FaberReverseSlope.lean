module

public import MandelbrotArea.FaberReverseReconstruction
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
# The logarithmic coefficients reduce to strictly lower degrees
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
namespace Reverse
open Symbol Lacunary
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

local notation "PP" => PowerSeries PS
local notation "Y" => (PowerSeries.X : PP)
variable {Δ Λ Γ : PP} {r' s' t₂ l' a' : ℕ}

public theorem log_coefficient (n j : ℕ) (e : j+1=2^n+i) :
    Symbol.slope (2^n*(2*j+1)) =
      cf i (speed * cf (j+1+i/shift n) (matrix n (i/shift n))) := by
  have h := reconstruction n j Form.one (by omega : 0+j+1=2^n+i)
  rwa [Nat.add_zero,mul_one,speed_coeff] at h

public theorem first_band (n j : ℕ) (e : j+1=2^n+i) (h : i < shift n) :
    Symbol.slope (2^n*(2*j+1)) =
      -(2*j+1:ℂ) * cf i (speed*layer (j+1)) := by
  rw [log_coefficient n j e,Nat.div_eq_of_lt h,Nat.add_zero,matrix,fit,
    Nat.sub_zero,Nat.zero_mul,pow_zero,map_one,one_mul,basis,Nat.mul_zero,pow_zero,mul_one,
    flux_coeff,Nat.cast_succ]
  have a : 1-2*((j:PS)+1) = C (-(2*j+1:ℂ)) := by
    rw [map_neg,map_add,map_one,map_mul,map_ofNat,map_natCast];ring
  rw [a,mul_left_comm,coeff_C_mul]

public lemma lower_index (n j : ℕ) (e : j+1=2^n+i) :
    i < 2^n*(2*j+1) := by
  have d : 0 < 2^n := by positivity
  exact (show i < 2*j+1 by omega).trans_le (Nat.le_mul_of_pos_left _ d)
end Reverse
end
end MandelbrotArea.Faber
