module

public import MandelbrotArea.FaberBlockIntercept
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
# A high-degree formula using only critical derivatives and coefficients beyond the first block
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
@[expose] public def rowCost (n j : ℕ) :=
  π * j * ‖coeff (rest n) j‖^2

@[expose] public def stop (n : ℕ) := 2^n-1 + shift n

public lemma stop_eq (n : ℕ) : stop n + 2 = 3*2^n := by
  have := shift_eq n
  unfold stop
  omega

public lemma block_sum (n : ℕ) : blockMass n = 4 * ∑ j ∈ range (stop n), rowCost n j := by
  have Z : ∑ j ∈ range (2^n-1), rowCost n j = 0 := by
    apply Finset.sum_eq_zero
    intro j e
    simp [rowCost,before (Finset.mem_range.mp e)]
  rw [stop,Finset.sum_range_add,Z,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [rowCost]
  ring

public lemma row_sum (n : ℕ) : HasSum (rowCost n)
    (π*degree n - ∫ c in MandelbrotArea.M, density (critical n) c) :=
  (orbit_energy n).congr_fun fun _ ↦ by rw [rowCost,rest_coeff]

@[expose] public def residual (n : ℕ) :=
  (∫ c in MandelbrotArea.M, density (critical n) c) +
    ∑' j, rowCost n (j+stop n)

public theorem residual_eq (n : ℕ) :
    4*residual n = (4*π-slope)*degree n + intercept n := by
  have E := (row_sum n).summable.sum_add_tsum_nat_add (stop n)
  rw [(row_sum n).tsum_eq] at E
  rw [residual,intercept,block_sum]
  linear_combination 4*E

public theorem residual_limit :
    Tendsto (fun n ↦ 4*(2*residual n-residual (n+1))) atTop
      (𝓝 (volume.real MandelbrotArea.M)) := by
  apply limit.congr'
  filter_upwards with n
  rw [difference_intercept]
  have b := residual_eq (n+1)
  rw [degree_double] at b
  linear_combination b - 2 * residual_eq n
end Block
end
end MandelbrotArea.Faber
