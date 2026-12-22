module

public import MandelbrotArea.FaberSliceCorrelation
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
# The positive Taylor degrees have a Toeplitz covariance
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

@[expose] public def covariance (i j : ℕ) :=
  if i ≤ j then mean (j-i) else conj (mean (i-j))

@[expose] public def lag (i j n : ℕ) :=
  if i ≤ n ∧ j ≤ n then form (n-i+1) (n-j+1)/2 else 0

public lemma hermitian (i j : ℕ) : conj (form i j) = form j i := by
  rw [form,form,Finset.sum_comm]
  simp only [map_sum,map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [gram_symm b a];ring

public lemma reflect_lag (i j n : ℕ) : conj (lag i j n) = lag j i n := by
  by_cases h : i ≤ n <;> by_cases t : j ≤ n <;> simp [lag,h,t,hermitian,map_ofNat]

public lemma direct (e : i ≤ j) : HasSum (lag i j) (mean (j-i)) := by
  rw [← hasSum_nat_add_iff' j]
  have h : (∑ n ∈ range j, lag i j n)=0 := by
    exact Finset.sum_eq_zero fun n t ↦ by
      rw [lag,ite_eq_right (by have := Finset.mem_range.mp t; omega)]
  rw [h,sub_zero]
  refine (correlations (j-i)).congr_fun fun n ↦ ?_
  rw [lag,ite_eq_left (by omega),Nat.add_sub_cancel,
    show n+j-i+1=n+1+(j-i) by omega]

public theorem both (i j : ℕ) : HasSum (lag i j) (covariance i j) := by
  rw [covariance]
  split
  · next e => exact direct e
  next e =>
    have t := (direct (le_of_not_ge e)).map Complex.conjCLE Complex.conjCLE.continuous
    refine t.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Complex.conjCLE_apply,reflect_lag]
end Slice
end
end MandelbrotArea.Faber
