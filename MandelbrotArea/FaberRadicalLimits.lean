module

public import MandelbrotArea.FaberRadicalWallis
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
# Limits of the boundary terms used for the two telescoping sums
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

@[expose] public def flux (j k : ℕ) := ((k:ℝ)^2/(k+j))*p k^2

@[expose] public def correction (j k : ℕ) := ((k:ℝ)/(k+j))^2*p k^2

public lemma p_limit : Tendsto (fun k ↦ p k^2) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ 2*(k:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  refine (limit.div_atTop h).congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  field_simp

public theorem flux_limit (j : ℕ) : Tendsto (flux j) atTop (𝓝 (1/π)) := by
  have h : Tendsto (fun k : ℕ ↦ (k:ℝ)*p k^2) atTop (𝓝 (1/π)) := by
    have a := (limit.sub p_limit).div_const 2
    rw [sub_zero,show 2/π/2=1/π by ring] at a
    exact a.congr' (Eventually.of_forall fun k ↦ by ring)
  have u : Tendsto (fun k : ℕ ↦ (k:ℝ)+j) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have q := (tendsto_const_nhds (x:=(j:ℝ))).div_atTop u
  have t := (q.const_sub 1).mul h
  rw [sub_zero,one_mul] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k e
  rw [flux]
  field_simp
  ring

public theorem correction_limit (j : ℕ) :
    Tendsto (correction j) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) p_limit
  · rw [correction]; positivity
  · rw [correction]
    apply mul_le_of_le_one_left (sq_nonneg _)
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
end Bernoulli
end
end MandelbrotArea.Faber
