module

public import MandelbrotArea.FaberChartKernel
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
# A degree-independent bound from two consecutive critical derivatives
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
public lemma step (n : ℕ) (c : ℂ) :
    deriv (critical (n+1)) c = 2*critical n c*deriv (critical n) c + 1 := by
  have d := (((critical_entire n c).hasDerivAt.pow 2).add (hasDerivAt_id' c)).deriv
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using! d

public lemma norm_step (h : c ∈ MandelbrotArea.M) (n : ℕ) :
    1 ≤ 4*‖deriv (critical n) c‖ + ‖deriv (critical (n+1)) c‖ := by
  let w := 2*critical n c*deriv (critical n) c
  have E : deriv (critical (n+1)) c - w = 1 := by
    rw [step,add_sub_cancel_left]
  have b : ‖w‖ ≤ 4*‖deriv (critical n) c‖ := by
    unfold w
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [critical_bound h n]
  have t := norm_sub_le (deriv (critical (n+1)) c) w
  rw [E,norm_one] at t
  linarith only [t,b]

public lemma consecutive (h : c ∈ MandelbrotArea.M) (n : ℕ) :
    1 ≤ 17 * (density (critical n) c + density (critical (n+1)) c) := by
  have a := pow_le_pow_left₀ zero_le_one (norm_step h n) 2
  rw [one_pow] at a
  unfold density
  nlinarith only [a,sq_nonneg (‖deriv (critical n) c‖ - 4*‖deriv (critical (n+1)) c‖)]

public lemma consecutive_weighted (h : c ∈ MandelbrotArea.M) (n : ℕ) :
    1 ≤ 5 * (4*density (critical n) c + density (critical (n+1)) c) := by
  have a := pow_le_pow_left₀ zero_le_one (norm_step h n) 2
  rw [one_pow] at a
  unfold density
  nlinarith only [a,sq_nonneg (‖deriv (critical n) c‖ - ‖deriv (critical (n+1)) c‖)]
end Pieces
end
end MandelbrotArea.Faber
