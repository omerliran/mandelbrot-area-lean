module

public import MandelbrotArea.FaberInverseTail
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
# Exact inverse normalization without loss at large degrees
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


public theorem decompose (d : ℕ) :
    remnant (d+1) (d+1) = 1 - ∑ i ∈ range d, charge i - ∑ i ∈ range (d+1), piece i := by
  have h := portion_total (range (d+1)) inverse
  have t := h.summable.sum_add_tsum_nat_add (d+1)
  rw [initial,h.tsum_eq,subtract] at t
  exact eq_sub_of_add_eq (add_comm _ _ |>.trans t)

public theorem no_escape :
    1 - ∑' i, charge i - ∑' i, piece i = 0 := by
  have a := (square_sum.hasSum.tendsto_sum_nat.const_sub 1).sub
    (summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have t : Tendsto (fun d ↦ remnant (d+1) (d+1)) atTop
      (𝓝 (1 - ∑' i, charge i - ∑' i, piece i)) :=
    a.congr' (Eventually.of_forall fun i ↦ (decompose i).symm)
  apply le_antisymm _ (ge_of_tendsto' t (fun _ ↦ nonneg _ _))
  have h (m : ℕ) : 1 - ∑' i, charge i - ∑' i, piece i ≤
      2*((2*π-2)*remainder m) := by
    have b : Tendsto (fun d ↦ remnant m (d+1)) atTop (𝓝 0) :=
      (tendsto_sum_nat_add (portion (range m) inverse)).comp (tendsto_add_atTop_nat 1)
    have u := (b.const_mul 2).add_const (2*((2*π-2)*remainder m))
    rw [mul_zero,zero_add] at u
    apply le_of_tendsto_of_tendsto t u
    filter_upwards [eventually_ge_atTop m] with d e
    exact tail_bound (by omega)
  have v : Tendsto remainder atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun i ↦ ‖inverse i‖^2)
  have u := (v.const_mul (2*π-2)).const_mul 2
  rw [mul_zero,mul_zero] at u
  exact ge_of_tendsto' u h

public theorem exact_sum : HasSum (fun i ↦ charge i + piece i) 1 := by
  refine (square_sum.add summable).hasSum_iff.mpr ?_
  rw [Summable.tsum_add square_sum summable]
  linarith only [no_escape]
end ReciprocalRow
end
end MandelbrotArea.Faber
