module

public import MandelbrotArea.FaberReverseKernel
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
# A sequence of homogeneous gaps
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

public lemma flux_gap (i : ℕ) : cf (i+1) (flux*row^(2*i+1)) = 0 := by
  have a : ((i+1:ℕ):PP) = C ((i+1:ℕ):PS) := (map_natCast C _).symm
  have v := congrArg (PowerSeries.coeff (i+1)) (flux_derivative row i)
  rw [a,coeff_C_mul,map_sub,coeff_C_mul,
    show derivative (row^(2*(i+1))) * Y = derivative (row^(2*(i+1))) * Y^1 by rw [pow_one],
    coeff_mul_X_pow,coeff_derivative,Nat.cast_succ,
    mul_comm (cf (i+1) (row^(2*(i+1)))),sub_self] at v
  refine (mul_eq_zero.mp v).resolve_left fun h ↦ ?_
  have u := congrArg PowerSeries.constantCoeff h
  rw [map_add,map_natCast,map_one,map_zero] at u
  exact (show (i:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero i) u

@[expose] public def basis (q : ℕ) := flux * row^(2*q)

public lemma basis_zero (q : ℕ) : constantCoeff (basis q) = 1 := by
  rw [basis,map_mul,flux_zero,map_pow,row_zero,one_pow,mul_one]

public lemma basis_gap (q j : ℕ) :
    cf (j+1+q) (basis q * row^(2*j+1)) = 0 := by
  rw [basis,mul_assoc,← pow_add,
    show 2*q+(2*j+1) = 2*(j+q)+1 by omega,show j+1+q=j+q+1 by omega,flux_gap]
end Reverse
end
end MandelbrotArea.Faber
