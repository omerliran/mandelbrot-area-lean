module

public import MandelbrotArea.FaberChartAlgebraic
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
# Uniform finite algebraic area tests for arbitrarily high degrees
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
public theorem certificate (n : ℕ) (J K : Finset Slot)
    (h : missing n J + missing (n+1) K < r/17) :
    volume.real exceptional < π*r := by
  have e := gap_control n J K
  rw [gap_eq,gap_eq] at e
  linarith only [e,mul_lt_mul_of_pos_left h Real.pi_pos]

public theorem algebraic_test :
    volume exceptional = 0 ↔ ∀ k : ℕ, ∃ n, k ≤ n ∧ ∃ J,
      missing n J + missing (n+1) J < 1/((n:ℝ)+1) := by
  have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul π
  rw [mul_zero] at t
  rw [test (ρ:=fun n ↦ π * (1/((n:ℝ)+1))) (fun _ ↦ by positivity) t,frequently_atTop]
  simp only [gap_eq,← mul_add,mul_lt_mul_iff_right₀ Real.pi_pos]

public theorem all_degrees (e : volume exceptional = 0) (I : Finset ℕ) (p : 0 < r) :
    ∃ J, ∀ n ∈ I, missing n J < r := by
  classical
  have T : ∀ᶠ J : Finset Slot in atTop, ∀ n ∈ I, missing n J < r := by
    apply (eventually_all_finset I).mpr
    intro n _
    have t := gap_limit n
    rw [vanishing e] at t
    filter_upwards [t.eventually (gt_mem_nhds (mul_pos Real.pi_pos p))] with J h
    apply (mul_lt_mul_iff_right₀ Real.pi_pos).mp
    rw [← gap_eq]
    exact h
  exact T.exists
end Pieces
end
end MandelbrotArea.Faber
