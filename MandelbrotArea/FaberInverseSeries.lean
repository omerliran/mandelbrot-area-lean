module

public import MandelbrotArea.FaberSliceUniform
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
# Causal inverse of the exact moment series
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
namespace ReciprocalRow
open Slice
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}


@[expose] public def series : PS := PowerSeries.mk Slice.mean
@[expose] public def inverse (n : ℕ) := cf n series⁻¹

public lemma origin : constantCoeff series = 1 := by
  rw [series,constantCoeff_mk,Slice.mean,ite_eq_left rfl]

public theorem recursion (n : ℕ) :
    ∑ i ∈ range (n+1), inverse i * Slice.mean (n-i) = if n=0 then 1 else 0 := by
  have t := congrArg (cf n) (PowerSeries.inv_mul_cancel series (origin.trans_ne one_ne_zero))
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ cf i series⁻¹ * cf j series)] at t
  simpa only [inverse,series,coeff_mk] using t

public lemma inv_zero : inverse 0 = 1 := by
  simpa [Slice.mean] using recursion 0

public lemma cancel (h : j ≤ d) :
    earlier (range d) inverse j + inverse j = if j=0 then 1 else 0 := by
  have t : earlier (range d) inverse j = ∑ i ∈ range j, inverse i * Slice.mean (j-i) := by
    rw [earlier]
    symm
    calc
      _ = ∑ i ∈ range j, inverse i * forward i j :=
        Finset.sum_congr rfl fun i e ↦ by rw [forward,ite_eq_left (Finset.mem_range.mp e)]
      _ = _ := Finset.sum_subset (Finset.range_mono h) (fun i _ e ↦ by
        rw [forward,ite_eq_right (by simpa using e),mul_zero])
  rw [t,← recursion,Finset.sum_range_succ,Nat.sub_self,
    show Slice.mean 0 = 1 by simp [Slice.mean],mul_one]

public lemma cancel_next (h : n+1 ≤ d) : echo (range d) inverse n = -inverse (n+1) := by
  have a := cancel h
  rw [earlier_succ,ite_eq_right (by omega)] at a
  exact eq_neg_of_add_eq_zero_left a
end ReciprocalRow
end
end MandelbrotArea.Faber
