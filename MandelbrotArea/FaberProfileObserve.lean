module

public import MandelbrotArea.FaberProfileGrowing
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
/-!
# Simultaneous recovery of any linearly bounded weight
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
namespace Profile
open Periods.RadialSum.TracePair.Rotation
open Real (circleAverage)

variable {B F W : ℂ → ℂ} {L p q : ℕ} {Y : ℕ → ℝ}

open Periods.Susceptibility (atOrigin origin_one origin_mul origin_scale)

variable {K : ℕ} {ξ ζ : ℕ × ℕ} {U V : ℕ × ℕ → ℝ}

variable {N : ℕ → ℕ}

@[expose] public def sample (U : ℕ × ℕ → ℝ) (K n : ℕ) :=
  ∑ x ∈ box K, U x * cost n x

public lemma observe_summable (h : ∀ x, |U x| ≤ weight x) :
    Summable (fun x ↦ U x * squareNorm x) := by
  refine target_summable.of_norm_bounded ?_
  intro x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ squareNorm x from sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

public lemma sample_error (h : ∀ x, |U x| ≤ weight x) (K n : ℕ) :
    ‖sample U K n - ∑ x ∈ box K, U x * squareNorm x‖ ≤ ∑ x ∈ box K, error n x := by
  rw [sample,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [Real.norm_eq_abs,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

public theorem observe (h : ∀ x, |U x| ≤ weight x) (u : Tendsto N atTop atTop)
    (b : ∀ᶠ n in atTop, N n * N n ≤ shift n) :
    Tendsto (fun n ↦ sample U (N n) n) atTop (𝓝 (∑' x, U x*squareNorm x)) := by
  have T : Tendsto (fun S : Finset (ℕ × ℕ) ↦ ∑ x ∈ S, U x*squareNorm x) atTop
      (𝓝 (∑' x, U x*squareNorm x)) := (observe_summable h).hasSum
  have v : Tendsto (fun n ↦ sample U (N n) n - ∑ x ∈ box (N n), U x*squareNorm x)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (error_limit u b)
      (fun _ ↦ _root_.norm_nonneg _) (fun n ↦ sample_error h _ _)
  simpa only [comp_apply,sub_add_cancel,zero_add] using v.add (T.comp (box_top.comp u))
end Profile
end
end MandelbrotArea.Faber
