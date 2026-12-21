module

public import MandelbrotArea.FaberSymbolBergman
public import MandelbrotArea.FaberProfileIndividual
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
public import Ray.Koebe.Gronwall
public import Ray.Multibrot.RayBound
public import Ray.Multibrot.Rinv
public import Ray.Dynamics.Postcritical
public import Ray.Multibrot.Postcritical
public import MandelbrotArea.RayMotion

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Finite disk energy of the exterior logarithmic derivative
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
open Profile
namespace Symbol
open Dynamical Shifts
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

public lemma derivative_cost (i : ℕ) :
    diskCost (deriv (pray 2)) i = 4 * expense 0 (i+1) := by
  rw [diskCost,wt,Reversion.diff,norm_mul,show ‖(i+1:ℂ)‖=(i+1:ℝ) by
    simpa using Complex.norm_natCast (i+1),expense,first_value,norm_mul,
    norm_neg,norm_inv,Nat.cast_succ]
  norm_num
  field_simp
  ring

public theorem derivative_sum :
    HasSum (diskCost (deriv (pray 2))) (4*Layers.size 0 - volume.real MandelbrotArea.M/π) := by
  have h := (hasSum_nat_add_iff' 1).mpr (cost_sum 0)
  rw [first_mass] at h
  simp only [Nat.cast_zero,zero_add,one_mul,Finset.sum_range_one,
    show expense 0 0 = 0 by simp [expense],sub_zero] at h
  simp_rw [funext derivative_cost]
  convert h.mul_left 4 using 1
  ring

@[expose] public def quotient (z : ℂ) := reciprocalC z * deriv (pray 2) z

public lemma quotient_analytic : AnalyticOnNhd ℂ quotient (ball 0 1) :=
  fun z u ↦ (reciprocalC_analytic z u).fun_mul (pray_analyticOnNhd z u).deriv

public lemma quotient_sum : Summable (diskCost quotient) := by
  refine summable_of_sum_range_le (c:=4^2 * ∑' i, diskCost (deriv (pray 2)) i)
    (cost_pos quotient) ?_
  intro n
  refine (disk_multiply reciprocalC_analytic (by norm_num : (0:ℝ) < 4)
    (fun _ a ↦ inverse_bound a) pray_at.deriv n).trans ?_
  exact mul_le_mul_of_nonneg_left (derivative_sum.summable.sum_le_tsum _ (fun i _ ↦ cost_pos _ i))
    (by positivity)
end Symbol
end
end MandelbrotArea.Faber
