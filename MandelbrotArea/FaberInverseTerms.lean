module

public import MandelbrotArea.FaberInverseSchur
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
# Uniform power coefficient bounds and radial summability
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
namespace ReciprocalRow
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


public lemma unit_energy (n : ℕ) : sectionEnergy 1 (n+1) = 1 := by
  rw [sectionEnergy,squares,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp [coeffs]
  intro i _ ne
  simp [coeffs,PowerSeries.coeff_one,ne]

public lemma individual (U : PS) (n : ℕ) :
    ‖cf n U‖^2 ≤ sectionEnergy U (n+1) := by
  rw [sectionEnergy,squares]
  exact Finset.single_le_sum (f:=fun i ↦ ‖coeffs U i‖^2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_self _))

public lemma high_bound (n k : ℕ) : ‖cf n (high^k)‖ ≤ (√factor)^k := by
  have t := power 1 (n+1) k
  rw [one_mul,unit_energy,mul_one] at t
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt factor_bounds.1]
  exact (individual _ _).trans t

@[expose] public def value (U : PS) (z : ℂ) := ∑' n, cf n U * z^n

public lemma convergence (h : ‖z‖ < 1) (a : ∀ n, ‖cf n U‖ ≤ r) :
    Summable (fun n ↦ ‖cf n U * z^n‖) := by
  refine ((summable_geometric_of_lt_one (_root_.norm_nonneg z) h).mul_left r).of_nonneg_of_le
    (fun _ ↦ _root_.norm_nonneg _) fun i ↦ ?_
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (a i) (by positivity)
end ReciprocalRow
end
end MandelbrotArea.Faber
