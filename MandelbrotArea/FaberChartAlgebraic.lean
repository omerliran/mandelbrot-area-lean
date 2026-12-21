module

public import MandelbrotArea.FaberChartCompute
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
# Every finite gap is pi times a specified real algebraic number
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
open Periods (components attracting exceptional components_cover component_open components_disjoint
  component_sub attracting_open exceptional_measurable all_subset critical_bound)
open Periods.Arc (extended)
open Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments (dirichlet one_to_one)
variable {U V : ↑components}
namespace Pieces
open Periods (central central_spec period index)
open Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments (coefficients_alg norm_square_alg)
open Lauricella (K)
@[expose] public def indexOf : Slot → ℕ := Sum.elim id Prod.snd

@[expose] public def value (n : ℕ) : Slot → ℂ :=
  Sum.elim (fun j ↦ (Table.read (Table.build (2^n+j)) n (2^n+j):ℂ))
    (fun x ↦ iterateCoeffs (Periods.Jet.value (central x.1).val (period x.1-1)) n x.2)

public lemma value_alg (n : ℕ) (x : Slot) : value n x ∈ K := by
  cases x with
  | inl j => exact K.algebraMap_mem _
  | inr x =>
    change iterateCoeffs _ n x.2 ∈ K
    rw [jet]
    suffices H : ∀ j, iterateCoeffs (coeff (extended x.1)) n j ∈ K from H _
    induction n with
    | zero => exact coefficients_alg _
    | succ n ih =>
      intro j
      rw [iterateCoeffs]
      exact K.add_mem (K.sum_mem fun _ _ ↦ K.mul_mem (ih _) (ih _)) (coefficients_alg _ _)

public lemma weight_eq (n : ℕ) (x : Slot) :
    square n x = π*((indexOf x:ℝ)*‖value n x‖^2) := by
  cases x with
  | inl j =>
    simp only [square,indexOf,value,Sum.elim_inl,id_eq,exterior_entry,mul_assoc]
  | inr x =>
    simp only [square,indexOf,value,Sum.elim_inr,inside,interior_entry,mul_assoc]

@[expose] public def missing (n : ℕ) (J : Finset Slot) : ℝ :=
  ((2^n:ℕ):ℝ) - ∑ x ∈ J, (indexOf x:ℝ)*‖value n x‖^2

public theorem missing_alg (n : ℕ) (J : Finset Slot) : IsAlgebraic ℚ (missing n J) := by
  apply (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  apply mem_algebraicClosure_iff.mp
  rw [missing,map_sub,map_natCast,map_sum]
  refine K.sub_mem (K.natCast_mem _) (K.sum_mem ?_)
  intro x _
  rw [map_mul,map_natCast]
  exact K.mul_mem (K.natCast_mem _) (norm_square_alg (value_alg n x))

public lemma gap_eq (n : ℕ) (J : Finset Slot) : gap n J = π*missing n J := by
  simp only [gap,missing,mul_sub,Finset.mul_sum,weight_eq]
end Pieces
end
end MandelbrotArea.Faber
