module

public import MandelbrotArea.FaberEdgeCorner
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
# The weighted derivative of the parameter series under one iteration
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

/-- Formal exterior Euler derivative before normalizing by degree. -/
@[expose] public def orbitEuler (n : ℕ) : PS :=
  2^n*cascadeSeries n-PowerSeries.derivative (cascadeSeries n)*X

public lemma orbitEuler_zero : orbitEuler 0 = Lacunary.speed*cascadeSeries 0 := by
  rw [orbitEuler,pow_zero,one_mul,speed_law]

public lemma monomial (j : ℕ) :
    derivative ((X:PS)^j) * X = (j:PS)*X^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,derivative_X,mul_one,
      Nat.succ_sub_one,pow_succ,mul_assoc]

public lemma shift_degree (n : ℕ) : (shift n:PS)+1=(2:PS)^(n+1) := by
  rw [shift,Nat.cast_sub (show 1 ≤ 2^(n+1) from one_le_pow₀ (by decide)),Nat.cast_one,sub_add_cancel,Nat.cast_pow,Nat.cast_ofNat]

public theorem orbitEuler_step (n : ℕ) :
    orbitEuler (n+1) = 2*cascadeSeries n*orbitEuler n + X^shift n * orbitEuler 0 := by
  have h : (shift n:PS) = 2^(n+1)-1 := eq_sub_of_add_eq (shift_degree n)
  rw [orbitEuler,orbitEuler,orbitEuler,series_step,map_add,sq,Derivation.leibniz,
    Derivation.leibniz]
  simp only [smul_eq_mul]
  simp only [add_mul, mul_assoc,monomial,h,pow_succ]
  ring
end Edge
end
end MandelbrotArea.Faber
