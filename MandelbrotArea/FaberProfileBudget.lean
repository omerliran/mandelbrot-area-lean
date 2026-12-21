module

public import MandelbrotArea.FaberProfileTypical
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
# Finite boxes and an absolutely summable weight for both indices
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

@[expose] public def box (K : ℕ) := range K ×ˢ range K

@[expose] public def weight (ξ : ℕ × ℕ) : ℝ := ξ.1 + 1 + (ξ.2:ℝ)

@[expose] public def target (ξ : ℕ × ℕ) :=
  weight ξ * squareNorm ξ

@[expose] public def along (n : ℕ) (ξ : ℕ × ℕ) :=
  MandelbrotArea.coeff (rest n) (place n ξ.1 ξ.2)

@[expose] public def prior (n : ℕ) (ξ : ℕ × ℕ) :=
  weight ξ * ‖leak n ξ.1 ξ.2‖^2

public lemma weight_nonneg (ξ : ℕ × ℕ) : 0 ≤ weight ξ := by unfold weight;positivity

public lemma target_nonneg (ξ : ℕ × ℕ) : 0 ≤ target ξ :=
  mul_nonneg (weight_nonneg _) (sq_nonneg _)

public lemma prior_nonneg (n : ℕ) (ξ : ℕ × ℕ) : 0 ≤ prior n ξ :=
  mul_nonneg (weight_nonneg _) (sq_nonneg _)

public lemma target_row (m : ℕ) :
    HasSum (fun j ↦ target (m,j)) (((m:ℝ)+1)*size m + normCost m) := by
  have e : HasSum (expense m) (normCost m) := (cost_sum m).summable.hasSum
  refine (((size_sum m).hasSum.mul_left ((m:ℝ)+1)).add e).congr_fun fun j ↦ ?_
  simp only [target,weight,squareNorm,expense,add_mul]

public lemma target_summable : Summable target := by
  rw [summable_prod_of_nonneg target_nonneg]
  refine ⟨fun m ↦ (target_row m).summable,?_⟩
  simp_rw [(target_row _).tsum_eq,← account]
  exact group_sum.summable.add sum_norm

public lemma mem_box : ξ ∈ box K ↔ ξ.1 < K ∧ ξ.2 < K := by simp [box]

public lemma box_top : Tendsto box atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro S
  exact S.eventually_all.mpr fun x _ ↦ by
    filter_upwards [eventually_gt_atTop x.1,eventually_gt_atTop x.2] with n a b
    exact mem_box.mpr ⟨a,b⟩
end Profile
end
end MandelbrotArea.Faber
