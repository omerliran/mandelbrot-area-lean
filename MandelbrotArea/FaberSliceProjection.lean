module

public import MandelbrotArea.FaberSliceSpectrum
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
# Positive definiteness and domination of the exterior convolution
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

public theorem dominance (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :
    π/8 * ‖output s p n‖^2 ≤ portion s p n := by
  rw [← leading_output,← (portion_sum s p n).tsum_eq]
  exact (portion_sum s p n).summable.le_tsum 0 (fun _ _ ↦ by positivity)

public lemma cumulative (s : Finset ℕ) (p : ℕ → ℂ) (d : ℕ) :
    ∑ n ∈ range d, portion s p n ≤ quadratic s p covariance := by
  rw [← (portion_total s p).tsum_eq]
  exact (portion_total s p).summable.sum_le_tsum _ fun i _ ↦ portion_nonneg s p i

public theorem projection (s : Finset ℕ) (p : ℕ → ℂ) :
    Summable (fun n ↦ π/8 * ‖output s p n‖^2) ∧
    ∑' n, π/8 * ‖output s p n‖^2 ≤ quadratic s p covariance := by
  have a := (portion_total s p).summable
  have b := a.of_nonneg_of_le (fun _ ↦ by positivity) (dominance s p)
  exact ⟨b,(b.tsum_le_tsum (dominance s p) a).trans_eq (portion_total s p).tsum_eq⟩

public theorem definite (s : Finset ℕ) (p : ℕ → ℂ) (t : i ∈ s)
    (u : p i ≠ 0) (v : ∀ j ∈ s, j < i → p j = 0) :
    0 < quadratic s p covariance := by
  have e : output s p i = p i * bcoeff 2 0 := by
    rw [output,Finset.sum_eq_single_of_mem i t,ite_eq_left le_rfl,Nat.sub_self]
    intro j hj ne
    split
    · rw [v j hj (by omega),zero_mul]
    rw [mul_zero]
  have a := dominance s p i
  rw [e] at a
  have h : bcoeff 2 0 ≠ 0 := by
    have b : weight (0+1) 0 ≠ 0 := top_ne 0
    rw [exterior] at b
    exact right_ne_zero_of_mul b
  have w := (portion_total s p).summable.le_tsum i (fun j _ ↦ portion_nonneg s p j)
  rw [(portion_total s p).tsum_eq] at w
  exact lt_of_lt_of_le (mul_pos (by positivity) (pow_pos
    (norm_pos_iff.mpr (mul_ne_zero u h)) _)) (a.trans w)
end Slice
end
end MandelbrotArea.Faber
