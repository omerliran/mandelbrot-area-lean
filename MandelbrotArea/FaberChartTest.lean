module

public import MandelbrotArea.FaberChartGap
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
# Unbounded successful degree pairs are sufficient for nullity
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
/-- Unbounded successful degrees suffice, with any positive error tending to zero. -/
public theorem test (p : ∀ n, 0 < ρ n) (t : Tendsto ρ atTop (𝓝 0)) :
    volume exceptional = 0 ↔ ∃ᶠ n in atTop, ∃ J,
      gap n J + gap (n+1) J < ρ n := by
  constructor
  · intro h
    exact (Eventually.of_forall fun n ↦ finite_pair h n (p n)).frequently
  intro h
  apply (measureReal_eq_zero_iff finite).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! u
  have a : 0 < volume.real exceptional/17 := by positivity
  obtain ⟨n,⟨J,b⟩,e⟩ := (h.and_eventually (t.eventually (gt_mem_nhds a))).exists
  linarith only [gap_control n J J,b,show ρ n < volume.real exceptional/17 from e]

public theorem test_nat :
    volume exceptional = 0 ↔ ∀ k : ℕ, ∃ n, k ≤ n ∧ ∃ J,
      gap n J + gap (n+1) J < 1/((n:ℝ)+1) := by
  rw [test (ρ:=fun n ↦ 1/((n:ℝ)+1)) (fun _ ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat,frequently_atTop]

public theorem test_pair :
    volume exceptional = 0 ↔ ∀ r : ℝ, 0 < r → ∃ n J K, gap n J + gap (n+1) K < r := by
  constructor
  · intro e r p
    obtain ⟨J,b⟩ := finite_pair e 0 p
    exact ⟨0,J,J,b⟩
  intro h
  apply (measureReal_eq_zero_iff finite).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! u
  obtain ⟨n,J,K,a⟩ := h _ (show 0 < volume.real exceptional/17 by positivity)
  linarith only [gap_control n J K,a]
end Pieces
end
end MandelbrotArea.Faber
