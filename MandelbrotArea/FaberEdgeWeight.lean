module

public import MandelbrotArea.FaberProjectArea
public import MandelbrotArea.FaberSliceArea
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
# The first weighted moment of a square convolution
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

/-- Multiplication by the layer variable after differentiation. -/
@[expose] public def weighted (n k : ℕ) := (1-2*(k:PS))*piece n k

@[expose] public def pair (α β : ℕ → PS) (m : ℕ) :=
  ∑ i ∈ range (m+1), α i*β (m-i)

public lemma swap (α β : ℕ → PS) (m : ℕ) :
    pair α β m = pair β α m := by
  rw [pair,pair,← Finset.sum_range_reflect (fun i ↦ α i*β (m-i))]
  refine Finset.sum_congr rfl fun i a ↦ ?_
  have v := Finset.mem_range.mp a
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (by omega : i ≤ m),mul_comm]

public lemma symmetric (n m : ℕ) :
    pair (piece n) (weighted n) m = (1-(m:PS))*conv (piece n) m := by
  have D : (2:PS) ≠ 0 := by
    intro e
    have t := congrArg PowerSeries.constantCoeff e
    rw [map_ofNat,map_zero] at t
    exact two_ne_zero t
  apply mul_left_cancel₀ D
  rw [two_mul,two_mul]
  conv_lhs => rhs;rw [swap]
  rw [pair,pair,conv,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i u ↦ ?_
  have v : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp u)
  rw [weighted,weighted,Nat.cast_sub v]
  ring
end Edge
end
end MandelbrotArea.Faber
