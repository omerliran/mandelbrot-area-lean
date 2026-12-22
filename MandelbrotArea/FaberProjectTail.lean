module

public import MandelbrotArea.FaberProjectWeights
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

public import Mathlib.RingTheory.PowerSeries.Derivative

public import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Two ways of summing the same nonnegative table
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
namespace BergmanProjection
open ReciprocalRow (series high filtered coeffs factor sectionEnergy)
open Slice
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}


@[expose] public def costAt (U : PS) (n : ℕ) := ‖cf n U‖^2 / ((n:ℝ)+1)

@[expose] public def allocation (U : PS) (n m : ℕ) :=
  if n ≤ m then weight m * ‖cf n U‖^2 else 0

public lemma nonneg (U : PS) (n m : ℕ) : 0 ≤ allocation U n m := by
  rw [allocation]
  split_ifs
  · exact mul_nonneg (weight_pos _).le (sq_nonneg _)
  exact le_rfl

public lemma fixed (U : PS) (n : ℕ) : HasSum (allocation U n) (costAt U n) := by
  rw [← hasSum_nat_add_iff' n]
  have e : ∑ i ∈ range n, allocation U n i = 0 := Finset.sum_eq_zero fun _ t ↦ by
    rw [allocation,ite_eq_right (not_le_of_gt (Finset.mem_range.mp t))]
  rw [e,sub_zero,costAt,div_eq_mul_one_div,mul_comm]
  exact ((shifted n).mul_right _).congr_fun fun i ↦ by rw [allocation,ite_eq_left (by omega)]

public lemma cutoff (U : PS) (m : ℕ) : HasSum (fun n ↦ allocation U n m)
    (weight m * sectionEnergy U (m+1)) := by
  have t : HasSum (fun n ↦ allocation U n m) (∑ n ∈ range (m+1), allocation U n m) :=
    hasSum_sum_of_ne_finset_zero (s:=range (m+1))
    (f:=fun n ↦ allocation U n m) fun n h ↦ by
      rw [allocation,ite_eq_right (by have := Finset.mem_range.not.mp h;omega)]
  rw [sectionEnergy,squares,Finset.mul_sum]
  convert t using 1
  exact Finset.sum_congr rfl fun i h ↦ by
    rw [allocation,ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp h))]
    rfl
end BergmanProjection
end
end MandelbrotArea.Faber
