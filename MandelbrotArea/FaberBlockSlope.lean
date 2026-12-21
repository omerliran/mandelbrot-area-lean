module

public import MandelbrotArea.FaberBlockCusp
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
# The full linear coefficient and an absolute estimate on the discarded part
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
public lemma amount_nonneg (j : ℕ) : 0 ≤ amount j := by unfold amount;positivity

public lemma amount_summable : Summable amount := by
  rw [← summable_nat_add_iff 1]
  apply Summable.of_nonneg_of_le (fun _ ↦ amount_nonneg _)
    _ ((summable_nat_add_iff 1).mpr cost_sum.summable)
  intro j
  exact le_mul_of_one_le_left (amount_nonneg _) (by simp)

@[expose] public def slope := π + ∑' j, amount j

public lemma amount_tail (n : ℕ) :
    scaleSum n + (∑' j, amount (j+width n)) = slope - π := by
  rw [slope,add_sub_cancel_left]
  exact amount_summable.sum_add_tsum_nat_add _

public lemma cost_tail (n : ℕ) :
    prefixMass n + (∑' j, cost (j+width n)) = π - volume.real MandelbrotArea.M := by
  rw [← cost_sum.tsum_eq]
  exact cost_sum.summable.sum_add_tsum_nat_add _

public lemma tail_compare (p : 1 ≤ n) :
    0 ≤ degree n * (∑' j, amount (j+width n)) ∧
    degree n * (∑' j, amount (j+width n)) ≤ ∑' j, cost (j+width n) := by
  constructor
  · exact mul_nonneg (by unfold degree;positivity) (tsum_nonneg fun _ ↦ amount_nonneg _)
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (((summable_nat_add_iff _).mpr amount_summable).mul_left _)
    ((summable_nat_add_iff _).mpr cost_sum.summable)
  intro j
  apply mul_le_mul_of_nonneg_right _ (amount_nonneg _)
  exact Nat.cast_le.mpr ((width_large p).trans (Nat.le_add_left _ _))
end Block
end
end MandelbrotArea.Faber
