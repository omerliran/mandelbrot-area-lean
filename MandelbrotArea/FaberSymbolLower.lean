module

public import MandelbrotArea.FaberSymbolFirst
public import MandelbrotArea.RescaleLocal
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
# Uniform control of the reciprocal by Schwarz's lemma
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

@[expose] public def reciprocalC (z : ℂ) := (pray 2 z)⁻¹

public lemma reciprocalC_analytic : AnalyticOnNhd ℂ reciprocalC (ball 0 1) :=
  fun z e ↦ (pray_analyticOnNhd z e).inv (pray_ne_zero e)

public theorem inverse_bound (u : z ∈ ball (0:ℂ) 1) : ‖reciprocalC z‖ ≤ 4 := by
  let F := fun w : ℂ ↦ w*reciprocalC w
  have hd : AnalyticOnNhd ℂ F (ball 0 1) :=
    fun w q ↦ analyticAt_id.mul (reciprocalC_analytic w q)
  have v : F 0 = 0 := zero_mul _
  have hM : MapsTo F (ball 0 1) (closedBall (F 0) 4) := by
    rw [v]
    intro w e
    rw [mem_closedBall_zero_iff]
    by_cases h : w = 0
    · norm_num [h,v]
    have s := Periods.Renorm.Visits.Rescaling.outside_small (c:=param w)
      (fun a ↦ exterior h (mem_ball_zero_iff.mp e) (Periods.all_subset a))
    change ‖w*(pray 2 w)⁻¹‖ ≤ 4
    rw [← div_eq_mul_inv,← reciprocal,norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
    linarith only [s]
  by_cases a : z = 0
  · norm_num [a,reciprocalC]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hM u
  rw [v,dist_zero_right,dist_zero_right,div_one,show F z = z*reciprocalC z from rfl,
    norm_mul,mul_comm] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr a)
end Symbol
end
end MandelbrotArea.Faber
