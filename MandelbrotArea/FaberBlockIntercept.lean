module

public import MandelbrotArea.FaberBlockSlope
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
# The constant in the asymptotic expansion is the signed area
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
@[expose] public def intercept (n : ℕ) := degree n * slope - blockMass n

public lemma intercept_eq (n : ℕ) : intercept n =
    π - prefixMass n + degree n * (∑' j, amount (j+width n)) := by
  rw [intercept,expand]
  linear_combination -(degree n)*(amount_tail n)

public lemma intercept_bounds (p : 1 ≤ n) :
    π - prefixMass n ≤ intercept n ∧
      intercept n ≤ 2*(π - prefixMass n)-volume.real MandelbrotArea.M := by
  rw [intercept_eq]
  obtain ⟨h,l⟩ := tail_compare p
  constructor <;> linarith only [h,l,cost_tail n]

public theorem intercept_limit :
    Tendsto intercept atTop (𝓝 (volume.real MandelbrotArea.M)) := by
  have f := prefix_limit.const_sub π
  rw [sub_sub_cancel] at f
  have g := (f.const_mul 2).sub_const (volume.real MandelbrotArea.M)
  rw [two_mul,add_sub_cancel_right] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' f g
    ((eventually_ge_atTop 1).mono fun _ e ↦ (intercept_bounds e).1)
    ((eventually_ge_atTop 1).mono fun _ e ↦ (intercept_bounds e).2)

public lemma difference_intercept (n : ℕ) :
    difference n = 2*intercept n - intercept (n+1) := by
  rw [difference,intercept,intercept,degree_double]
  ring
end Block
end
end MandelbrotArea.Faber
