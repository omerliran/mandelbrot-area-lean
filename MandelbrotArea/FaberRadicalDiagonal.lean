module

public import MandelbrotArea.FaberRadicalSecond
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
# The closed constant mass and its complementary diagonal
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
namespace Bernoulli
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Hardy Lacunary
open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}

@[expose] public def running (j : ℕ) :=
  ∑ i ∈ range j, partialSquare i / (((i:ℝ)+1)*(2*i+1))

public theorem augmented_sum (j : ℕ) :
    HasSum (augmented j) (1-2/π*running j) := by
  induction j with
  | zero =>
    have h := telescope (augmented_nonneg 0) p_limit.neg
      (show HasSum (fun _ : ℕ ↦ (0:ℝ)) 0 from hasSum_zero) (fun k ↦ by
        rw [upper,correction,Nat.cast_zero,add_zero,div_self (by positivity),p_zero]
        ring)
    simpa [p_zero,running] using h
  | succ j ih =>
    let q := 2/(((j:ℝ)+1)*(2*j+1))
    have h := telescope (augmented_nonneg (j+1))
      ((correction_limit (j+1)).const_mul (-(p (j+1)^2)))
      (ih.sub ((moment_sum j).mul_left q)) (fun k ↦ by
        dsimp only [q]
        rw [upper (j+1),lower]
        ring)
    rw [show correction (j+1) 0=0 by simp [correction],mul_zero,
      sub_zero,zero_add] at h
    convert h using 1
    rw [running,Finset.sum_range_succ,← running]
    unfold q
    ring

@[expose] public def tailMass (j : ℕ) :=
  2/π*(running j + partialSquare j/(2*(j:ℝ)+1))

public theorem diagonal_sum (j : ℕ) :
    HasSum (constantMass j) (1-tailMass j) := by
  have h := (augmented_sum j).sub ((moment_sum j).mul_left (2/(2*(j:ℝ)+1)))
  simp only [augmented,add_sub_cancel_right] at h
  convert h using 1
  rw [tailMass]
  ring
end Bernoulli
end
end MandelbrotArea.Faber
