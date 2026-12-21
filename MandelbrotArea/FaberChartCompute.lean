module

public import MandelbrotArea.FaberChartTest
public import MandelbrotArea.RadialSumInversionConcentrationAlgebraic
public import MandelbrotArea.Coefficients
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
# The finite coefficient inputs from rational cascade arithmetic and component centers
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
@[expose] public def iterateCoeffs (v : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, j => v j
  | n+1, j => (∑ i ∈ Finset.range (j+1),
      iterateCoeffs v n i * iterateCoeffs v n (j-i)) + v j

public lemma iterate_eq (U : ↑components) (n j : ℕ) :
    iterateCoeffs (coeff (extended U)) n j = coeff (critical n ∘ extended U) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have a := chart_analytic (dyadic n).entire U 0 (mem_ball_self one_pos)
    have b := dirichlet U 0 (mem_ball_self one_pos)
    have E : critical (n+1) ∘ extended U = fun z ↦
        (critical n ∘ extended U) z * (critical n ∘ extended U) z + extended U z := by
      funext z
      simp only [Function.comp_apply,critical,pow_two]
    rw [E,coeff_add (a.fun_mul a) b,coeff_mul a a,iterateCoeffs]
    simp only [ih]

public lemma jet (U : ↑components) :
    Periods.Jet.value (central U).val (period U-1) = coeff (extended U) := by
  have u : index (central U) = period U-1 := by rw [index,central_spec]
  funext j
  rw [← u,Periods.Jet.value_eq,Periods.RadialSum.LogDisk.coefficient_eq]

public lemma exterior_entry (n j : ℕ) : coeff (rest n) j =
    (Table.read (Table.build (2^n+j)) n (2^n+j):ℂ) := by
  rw [rest_coeff,Table.build_correct _ _ _ le_rfl]

public lemma interior_entry (U : ↑components) (n j : ℕ) :
    coeff (critical n ∘ extended U) j =
    iterateCoeffs (Periods.Jet.value (central U).val (period U-1)) n j := by
  rw [jet,iterate_eq]
end Pieces
end
end MandelbrotArea.Faber
