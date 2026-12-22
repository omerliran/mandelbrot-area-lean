module

public import MandelbrotArea.FaberSliceTotal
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
# Strict positive weights and the distinguished exterior coefficient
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
open Block Layers
open Profile
namespace Slice
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Hardy Lacunary
open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}
open Bernoulli (p)

public theorem bound (n k : ℕ) :
    (2*(k:ℝ)+1)*‖Hardy.entry 0 k (n+1)‖^2 ≤ 2/π*cost n := by
  rw [← (mass n).tsum_eq]
  exact (mass n).summable.le_tsum _ (fun _ _ ↦ by positivity)

public theorem cost_pos (n : ℕ) : 0 < cost n := by
  by_contra! h
  have z : band (n+1) = 0 := by
    ext k
    rw [map_zero]
    cases k with
    | zero => rw [slice_coeff,layer_zero,coeff_one,ite_eq_right (by omega)]
    | succ k =>
      rw [entry_coeff]
      have b := (bound n k).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
      by_contra e
      exact (show 0 < (2*(k:ℝ)+1)*‖Hardy.entry 0 k (n+1)‖^2 by positivity).not_ge b
  apply top_ne n
  rw [poly,z,zero_mul,map_zero]

public theorem coordinate (n : ℕ) : weight (n+1) 0 = Hardy.entry 0 0 (n+1) := by
  have t := entry (Nat.succ_pos n) 0
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),slide,
    ite_eq_left (by omega),Nat.sub_zero,root,Bernoulli.p_zero] at t
  · simpa using t.symm
  intro a _ h
  rw [slide,ite_eq_right (by omega),Complex.ofReal_zero,mul_zero]

public theorem exterior (n : ℕ) : weight (n+1) 0 = -(2:ℂ)⁻¹ * bcoeff 2 n := by
  rw [coordinate,← entry_coeff,slice_coeff]
  exact Symbol.first_value (n+1)
end Slice
end
end MandelbrotArea.Faber
