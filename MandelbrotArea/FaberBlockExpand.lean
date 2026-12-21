module

public import MandelbrotArea.FaberBlockMass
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
# Exact decomposition into a growing and a bounded term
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
public lemma mass_first (n : ℕ) :
    4*π*((2^n-1+0:ℕ):ℝ)*‖coeff (rest n) (2^n-1+0)‖^2 = π*(degree n-1) := by
  rw [Nat.add_zero,leading,norm_div,norm_neg,norm_one,Complex.norm_ofNat,
    Nat.cast_sub (by exact Nat.one_le_two_pow),Nat.cast_one,degree]
  ring

public lemma mass_next (h : j < width n) :
    4*π*((2^n-1+(j+1):ℕ):ℝ)*‖coeff (rest n) (2^n-1+(j+1))‖^2 =
      cost j + degree n*amount j := by
  have q : j+1 < shift n := by rw [← width_add];omega
  rw [show 2^n-1+(j+1) = 2^n+j by have p := Nat.one_le_two_pow (n:=n);omega,
    shifted q,norm_div,norm_neg,Complex.norm_ofNat,Nat.cast_add,degree,cost,amount]
  ring

public theorem expand (n : ℕ) :
    blockMass n = prefixMass n + degree n * scaleSum n + π*(degree n-1) := by
  rw [blockMass,← width_add,Finset.sum_range_succ',mass_first,prefixMass,scaleSum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ e ↦ mass_next (Finset.mem_range.mp e)

public lemma cost_sum : HasSum cost (π - volume.real MandelbrotArea.M) := by
  exact area_row.congr_fun fun _ ↦ by rw [cost,amount];ring

public lemma prefix_limit : Tendsto prefixMass atTop (𝓝 (π - volume.real MandelbrotArea.M)) :=
  cost_sum.tendsto_sum_nat.comp width_top

public lemma prefix_bound (n : ℕ) : prefixMass n ≤ π - volume.real MandelbrotArea.M := by
  rw [← cost_sum.tsum_eq]
  exact cost_sum.summable.sum_le_tsum _ fun _ _ ↦ by unfold cost amount;positivity
end Block
end
end MandelbrotArea.Faber
