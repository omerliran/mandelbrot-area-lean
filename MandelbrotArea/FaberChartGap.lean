module

public import MandelbrotArea.FaberChartDefect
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
# Finite tests from any two consecutive rows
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
/-- Missing mass after using the finite set J in row n. -/
@[expose] public def gap (n : ℕ) (J : Finset Slot) := π*(2^n:ℕ) - ∑ x ∈ J, square n x

public lemma gap_limit (n : ℕ) :
    Tendsto (gap n) atTop (𝓝 (defect n)) := by
  have h : Tendsto (fun J : Finset Slot ↦ ∑ x ∈ J, square n x) atTop
      (𝓝 (π*(2^n:ℕ) - defect n)) := square_sum n
  simpa only [sub_sub_cancel] using! h.const_sub (π*(2^n:ℕ))

public lemma gap_lower (n : ℕ) (J : Finset Slot) : defect n ≤ gap n J := by
  have e := (square_sum n).summable.sum_le_tsum J fun x _ ↦ square_nonneg n x
  rw [(square_sum n).tsum_eq] at e
  unfold gap
  linarith only [e]

public lemma gap_nonneg (n : ℕ) (J : Finset Slot) : 0 ≤ gap n J :=
  (defect_nonneg n).trans (gap_lower n J)

public lemma gap_control (n : ℕ) (J K : Finset Slot) :
    volume.real exceptional ≤ 17*(gap n J + gap (n+1) K) := by
  linarith only [control n,gap_lower n J,gap_lower (n+1) K]

public lemma gap_weighted (n : ℕ) (J K : Finset Slot) :
    volume.real exceptional ≤ 20*gap n J + 5*gap (n+1) K := by
  linarith only [weighted n,gap_lower n J,gap_lower (n+1) K]

public lemma finite_pair (e : volume exceptional = 0) (n : ℕ) (p : 0 < r) :
    ∃ J, gap n J + gap (n+1) J < r := by
  classical
  have h := (gap_limit n).add (gap_limit (n+1))
  rw [vanishing e,vanishing e,add_zero] at h
  exact (h.eventually (gt_mem_nhds p)).exists
end Pieces
end
end MandelbrotArea.Faber
