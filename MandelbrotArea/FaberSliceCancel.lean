module

public import MandelbrotArea.FaberSliceSquare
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
# Vanishing at one removes the possible power-series denominator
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

public theorem reduced_square (i : ℕ) :
    conv poly i * (1-X) = right i - C (a 0 i)*X := by
  rw [← band_square,add_sub_cancel_right,← radical_square]
  unfold conv
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [factor j,factor (i-j),sq,mul_mul_mul_comm]

public lemma sum_shift (t : PS) (n : ℕ) :
    ∑ k ∈ range (n+1), cf k (t*(1-X)) = cf n t := by
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,mul_sub,mul_one,map_sub,
      show (X:PS)=X^1 from (pow_one _).symm,coeff_mul_X_pow]
    ring

public lemma sum_mono (e : j ≤ n) (v : ℂ) :
    ∑ k ∈ range (n+1), cf k (C v*X^j) = v := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),
    coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one]
  intro k _ b
  rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]

public lemma sum_right (e : 2*i ≤ n) :
    ∑ k ∈ range (n+1), cf k (right i) = a 0 i := by
  simp only [right,map_sum]
  rw [Finset.sum_comm,Layers.recover (L:=i+1) (by rw [show shift 0=1 by decide,mul_one]; omega)]
  refine Finset.sum_congr rfl fun k b ↦ ?_
  have q := Finset.mem_range.mp b
  rw [sum_mono (by omega),piece,show shift 0=1 by decide,mul_one,coeff_mul_X_pow',
    ite_eq_left (by omega)]

public theorem vanishing (b : 0 < i) (e : 2*i ≤ n) : cf n (conv poly i) = 0 := by
  rw [← sum_shift,reduced_square]
  simp only [map_sub,Finset.sum_sub_distrib]
  rw [sum_right e,show (X:PS)=X^1 from (pow_one _).symm,sum_mono (by omega),sub_self]
end Slice
end
end MandelbrotArea.Faber
