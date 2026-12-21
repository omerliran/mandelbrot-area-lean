module

public import MandelbrotArea.FaberProfilePast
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
# An absolute error bound for signed and unsigned weights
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

@[expose] public def cost (n : ℕ) (ξ : ℕ × ℕ) := ‖along n ξ‖^2
@[expose] public def error (n : ℕ) (ξ : ℕ × ℕ) :=
  weight ξ * |cost n ξ - squareNorm ξ|

public lemma error_nonneg (n : ℕ) (ξ : ℕ × ℕ) : 0 ≤ error n ξ :=
  mul_nonneg (weight_nonneg _) (abs_nonneg _)

public lemma err_point (h : ξ.2 < shift n) :
    error n ξ ≤ prior n ξ + 2*(√(prior n ξ)*√(target ξ)) := by
  have a := weight_nonneg ξ
  have s : along n ξ = leak n ξ.1 ξ.2 + value ξ.1 ξ.2 := separate h _
  rw [error,cost,s,squareNorm]
  apply (mul_le_mul_of_nonneg_left (sq_distance _ _) a).trans
  rw [prior,target,squareNorm,Real.sqrt_mul a,Real.sqrt_mul a,
    Real.sqrt_sq (_root_.norm_nonneg _),Real.sqrt_sq (_root_.norm_nonneg _),mul_mul_mul_comm
      (√(weight ξ)),Real.mul_self_sqrt a]
  exact le_of_eq (by ring)

public lemma error_total (e : K ≤ shift n) :
    ∑ x ∈ box K, error n x ≤ (∑ x ∈ box K, prior n x) +
      2*(√(∑ x ∈ box K, prior n x)*√(∑ x ∈ box K, target x)) := by
  have t := Real.sum_mul_le_sqrt_mul_sqrt (box K) (fun x ↦ √(prior n x))
    (fun x ↦ √(target x))
  simp only [Real.sq_sqrt (prior_nonneg _ _),Real.sq_sqrt (target_nonneg _)] at t
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left t zero_le_two))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ h ↦ err_point ((mem_box.mp h).2.trans_le e)
end Profile
end
end MandelbrotArea.Faber
