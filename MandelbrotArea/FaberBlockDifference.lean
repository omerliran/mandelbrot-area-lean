module

public import MandelbrotArea.FaberBlockExpand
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

/-!
# Dyadic cancellation with a finite positive error term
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
namespace Block
public lemma scale_change (n : ℕ) : scaleSum (n+1) - scaleSum n =
    ∑ j ∈ Finset.Ico (width n) (width (n+1)), amount j := by
  unfold scaleSum
  rw [← Finset.sum_range_add_sum_Ico amount (width_step n),add_sub_cancel_left]

public lemma prefix_change (n : ℕ) : prefixMass (n+1) - prefixMass n =
    ∑ j ∈ Finset.Ico (width n) (width (n+1)), cost j := by
  unfold prefixMass
  rw [← Finset.sum_range_add_sum_Ico cost (width_step n),add_sub_cancel_left]

public lemma changes (p : 1 ≤ n) :
    0 ≤ degree n * (scaleSum (n+1)-scaleSum n) ∧
    degree n * (scaleSum (n+1)-scaleSum n) ≤ prefixMass (n+1)-prefixMass n := by
  rw [scale_change,prefix_change,Finset.mul_sum]
  constructor
  · exact Finset.sum_nonneg fun _ _ ↦ by unfold degree amount;positivity
  apply Finset.sum_le_sum
  intro j e
  apply mul_le_mul_of_nonneg_right _ (by unfold amount;positivity)
  exact Nat.cast_le.mpr ((width_large p).trans (Finset.mem_Ico.mp e).1)

/-- Cancel the linear term by doubling the degree. -/
@[expose] public def difference (n : ℕ) := blockMass (n+1) - 2*blockMass n

public lemma difference_eq (n : ℕ) : difference n = π - prefixMass n +
    (prefixMass (n+1)-prefixMass n) + 2*degree n * (scaleSum (n+1)-scaleSum n) := by
  rw [difference,expand,expand,degree_double]
  ring

public theorem bounds (p : 1 ≤ n) :
    π - prefixMass n ≤ difference n ∧
    difference n ≤ π - prefixMass n + 3*(prefixMass (n+1)-prefixMass n) := by
  obtain ⟨q,w⟩ := changes p
  rw [difference_eq]
  constructor <;> linarith only [q,w]
end Block
end
end MandelbrotArea.Faber
