module

public import MandelbrotArea.FaberInverseLaw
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
# Exact coefficients after multiplication by the inverse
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


@[expose] public def high : PS := 1-series⁻¹
@[expose] public def coeffs (U : PS) (n : ℕ) := cf n U
@[expose] public def sectionEnergy (U : PS) (d : ℕ) := squares (range d) (coeffs U)
@[expose] public def filtered (U : PS) (d : ℕ) :=
  quadratic (range d) (coeffs (U*series⁻¹)) covariance

public lemma multiply (U : PS) (n : ℕ) :
    cf n (U*series) = ∑ i ∈ range (n+1), coeffs U i * Slice.mean (n-i) := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ cf i U * cf j series)]
  simp only [coeffs,series,coeff_mk]

public lemma echo_coefficient (U : PS) (h : j ≤ d) :
    earlier (range d) (coeffs (U*series⁻¹)) j = coeffs (U*high) j := by
  let t := U*series⁻¹
  have a : earlier (range d) (coeffs t) j = ∑ i ∈ range j, coeffs t i * Slice.mean (j-i) := by
    rw [earlier]
    symm
    calc
      _ = ∑ i ∈ range j, coeffs t i * forward i j :=
        Finset.sum_congr rfl fun i e ↦ by rw [forward,ite_eq_left (Finset.mem_range.mp e)]
      _ = _ := Finset.sum_subset (Finset.range_mono h) (fun i _ e ↦ by
        rw [forward,ite_eq_right (by simpa using e),mul_zero])
  have b := multiply t j
  rw [show t*series=U by
    rw [show t=U*series⁻¹ from rfl,mul_assoc,PowerSeries.inv_mul_cancel _ (origin.trans_ne one_ne_zero),mul_one],
    Finset.sum_range_succ,Nat.sub_self,show Slice.mean 0=1 by simp [Slice.mean],mul_one,← a] at b
  rw [high,mul_sub,mul_one,coeffs, map_sub,b,← show coeffs t j = cf j (U*series⁻¹) from rfl,add_sub_cancel_right]
end ReciprocalRow
end
end MandelbrotArea.Faber
