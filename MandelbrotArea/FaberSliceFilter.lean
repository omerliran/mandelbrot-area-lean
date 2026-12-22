module

public import MandelbrotArea.FaberSliceLag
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
# Finite arithmetic for each degree of a polynomially filtered row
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

public theorem portion_sum (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ π/2*((2*(k:ℝ)+1)*‖transform s p n k‖^2))
      (portion s p n) := by
  have t := hasSum_sum (s:=s) fun i _ ↦ hasSum_sum (s:=s) fun j _ ↦
    (sum_lag i j n).mul_left (p i * conj (p j))
  refine (Complex.hasSum_re t).congr_fun fun k ↦ ?_
  have u : (∑ i ∈ s, ∑ j ∈ s, p i * conj (p j) *
      ((π:ℂ)/2*((2*(k:ℂ)+1)*stream i n k*conj (stream j n k)))) =
      (π:ℂ)/2*((2*(k:ℂ)+1)*(transform s p n k * conj (transform s p n k))) := by
    rw [transform,map_sum,Finset.sum_mul_sum]
    simp only [Finset.mul_sum,map_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [u,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  norm_cast

public theorem portion_total (s : Finset ℕ) (p : ℕ → ℂ) :
    HasSum (portion s p) (quadratic s p covariance) := by
  have h := hasSum_sum (s:=s) fun i _ ↦ hasSum_sum (s:=s) fun j _ ↦
    (both i j).mul_left (p i * conj (p j))
  exact Complex.hasSum_re h

public lemma portion_nonneg (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :
    0 ≤ portion s p n := (portion_sum s p n).nonneg fun _ ↦ by positivity
end Slice
end
end MandelbrotArea.Faber
