module

public import MandelbrotArea.FaberSliceShift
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
# Expansion of each entry in finitely many translates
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
namespace Slice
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
open Bernoulli (p)

@[expose] public def weight (i a : ℕ) := cf (a+1) (poly i)

public lemma expansion (i : ℕ) (h : 0 < i) :
    poly i = ∑ a ∈ range (2*i-1), C (weight i a)*X^(a+1) := by
  ext k
  rw [map_sum]
  cases k with
  | zero =>
    rw [poly_start h]
    exact (Finset.sum_eq_zero fun a _ ↦ by
      rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]).symm
  | succ k =>
    by_cases e : k < 2*i-1
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr e),coeff_C_mul,coeff_X_pow,
        ite_eq_left rfl,mul_one,weight]
      intro a _ l
      rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]
    rw [degree i h _ (by omega)]
    symm
    refine Finset.sum_eq_zero fun a r ↦ ?_
    have t := Finset.mem_range.mp r
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]

public theorem entry (h : 0 < i) (k : ℕ) :
    Hardy.entry 0 k i = ∑ a ∈ range (2*i-1), weight i a * (slide a k:ℂ) := by
  rw [← entry_coeff,factor,expansion _ h,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_right_comm,coeff_mul_X_pow',slide]
  split
  · next e =>
    rw [ite_eq_left (by omega),coeff_C_mul,radical_root,Nat.succ_sub_succ_eq_sub]
  · next e => rw [ite_eq_right (by omega),Complex.ofReal_zero,mul_zero]
end Slice
end
end MandelbrotArea.Faber
