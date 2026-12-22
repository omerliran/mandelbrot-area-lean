module

public import MandelbrotArea.FaberSliceBound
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
# Conditioning independent of the finite set of delays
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

public theorem finite_coercive (s : Finset ℕ) (p : ℕ → ℂ) :
    (quadratic s p covariance - squares s p)^2 ≤
    (2*π-4)*quadratic s p covariance * squares s p := by
  have a : s ⊆ range (s.sup id+1) :=
    fun i h ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) h))
  have w := (Finset.sum_le_sum_of_subset_of_nonneg a
    (f:=fun i ↦ ‖earlier s p i‖^2) (fun _ _ _ ↦ sq_nonneg _)).trans
    (scalar_cost s p _)
  have h := (pair_sq s p (earlier s p)).trans
    (mul_le_mul_of_nonneg_right w
      (show 0 ≤ squares s p from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [expand] at h ⊢
  linarith only [h]

public lemma bounds {A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (h : (A-B)^2 ≤ (2*π-4)*A*B) :
    A ≤ (2*π-2)*B ∧ B ≤ (2*π-2)*A := by
  constructor
  · rcases a.eq_or_lt with e|e
    · rw [← e]
      exact mul_nonneg (by linarith [base_mass.nonneg fun k ↦ mul_nonneg (density_nonneg k) (sq_nonneg _)]) b
    apply le_of_mul_le_mul_left _ e
    linarith only [h,sq_nonneg B]
  rcases b.eq_or_lt with e|e
  · rw [← e]
    exact mul_nonneg (by linarith [base_mass.nonneg fun k ↦ mul_nonneg (density_nonneg k) (sq_nonneg _)]) a
  apply le_of_mul_le_mul_left _ e
  linarith only [h,sq_nonneg A]

public theorem uniform (s : Finset ℕ) (p : ℕ → ℂ) :
    quadratic s p covariance ≤ (2*π-2)*squares s p ∧
    squares s p ≤ (2*π-2)*quadratic s p covariance :=
  bounds ((portion_total s p).nonneg (portion_nonneg s p))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (finite_coercive s p)
end Slice
end
end MandelbrotArea.Faber
