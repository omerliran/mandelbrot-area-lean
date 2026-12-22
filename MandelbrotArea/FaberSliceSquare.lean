module

public import MandelbrotArea.FaberSliceBand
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
# A finite polynomial on the right of the sliced square identity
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

@[expose] public def right (i : ℕ) : PS :=
  ∑ k ∈ range (i+1), C (cf (i-k) (layer k))*X^(2*k)

public lemma even (i j : ℕ) :
    cf (2*j) (right i) = cf i (X^j * layer j) := by
  rw [right,map_sum,mul_comm (X^j),coeff_mul_X_pow']
  by_cases t : j ≤ i
  · rw [ite_eq_left t,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),
      coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one]
    intro k _ e
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]
  rw [ite_eq_right t]
  refine Finset.sum_eq_zero fun k e ↦ ?_
  have h := Finset.mem_range.mp e
  rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]

public lemma odd (i j : ℕ) : cf (2*j+1) (right i) = 0 := by
  rw [right,map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]

public theorem band_square (i : ℕ) :
    conv band i + C (a 0 i)*X = right i := by
  ext k
  rw [map_add,across,coeff_C_mul,coeff_X,← series_coeff]
  have e := congrArg (PowerSeries.coeff i)
    (Layers.square half (cascadeSeries 0) X half_ok k)
  rw [map_add] at e
  change cf i (conv layer k) + _ = _ at e
  rw [show cf i (if k=1 then cascadeSeries 0 else 0) =
        cf i (cascadeSeries 0)*(if k=1 then (1:ℂ) else 0) by split <;> simp] at e
  rw [e]
  by_cases u : 2 ∣ k
  · obtain ⟨j,rfl⟩ := u
    rw [ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide),even]
    rfl
  obtain ⟨j,rfl⟩ : ∃ j, k=2*j+1 := ⟨k/2,by omega⟩
  rw [ite_eq_right u,map_zero,odd]
end Slice
end
end MandelbrotArea.Faber
