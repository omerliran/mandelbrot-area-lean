module

public import MandelbrotArea.FaberRadicalMass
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
# Wallis limits for central binomial coefficients with fixed separation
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

public lemma p_mono : Antitone p := by
  apply antitone_nat_of_succ_le
  intro k
  rw [Bernoulli.p_succ]
  exact mul_le_of_le_one_left (Bernoulli.p_pos _).le
    ((div_le_one (by positivity)).mpr (by linarith))

public lemma pair_limit (d : ℕ) :
    Tendsto (fun k ↦ p k*p (k+d)) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ mul_nonneg (Bernoulli.p_pos _).le (Bernoulli.p_pos _).le)
    (fun k ↦ ?_) Bernoulli.p_limit
  rw [sq]
  exact mul_le_mul_of_nonneg_left (p_mono (Nat.le_add_right ..)) (Bernoulli.p_pos _).le

public theorem scaled_limit (d : ℕ) :
    Tendsto (fun k : ℕ ↦ (2*(k:ℝ)+1)*(p k*p (k+d))) atTop (𝓝 (2/π)) := by
  have t : Tendsto (fun k : ℕ ↦ (2*(k:ℝ)+1)*p (k+d)^2) atTop (𝓝 (2/π)) := by
    have v := (Bernoulli.limit.comp (tendsto_add_atTop_nat d)).sub
      ((Bernoulli.p_limit.comp (tendsto_add_atTop_nat d)).const_mul (2*(d:ℝ)))
    rw [mul_zero,sub_zero] at v
    exact v.congr' (Eventually.of_forall fun k ↦ by simp only [comp_apply,Nat.cast_add];ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t Bernoulli.limit (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (p_mono (Nat.le_add_right ..)) (Bernoulli.p_pos _).le) (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (p_mono (Nat.le_add_right ..)) (Bernoulli.p_pos _).le) (by positivity)
end Slice
end
end MandelbrotArea.Faber
