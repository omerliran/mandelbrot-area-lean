module

public import MandelbrotArea.FaberShiftAll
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
# The first row and the exterior conformal map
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

public lemma pray_at : AnalyticAt ℂ (pray 2) 0 :=
  pray_analyticOnNhd _ (mem_ball_self one_pos)

public lemma first (u : z ∈ ball (0:ℂ) 1) :
    regular (0+1) z = (-(2:ℂ)⁻¹)*pray 2 z := by
  rw [regular,cascade_zero u,level_one,neg_mul]

public theorem first_value (j : ℕ) : value 0 j = (-(2:ℂ)⁻¹)*coeff (pray 2) j := by
  have h : regular (0+1) =ᶠ[𝓝 0] fun z ↦ (-(2:ℂ)⁻¹)*pray 2 z :=
    by filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z e using first e
  rw [← taylor_value,coeff_congr h,Reversion.scale pray_at]

public theorem upper (u : z ∈ ball (0:ℂ) 1) : ‖pray 2 z‖ ≤ 2 := by
  by_cases e : z = 0
  · simp [e]
  have i : z ∈ punctured := ⟨u,e⟩
  have s := exterior_series i
  have h := (s.summable.le_tsum 0 (fun m _ ↦ term_pos m z)).trans
    (s.tsum_eq.trans_le (sub_le_self _ (bounds i).1))
  rw [Dynamical.term,first u,norm_mul,norm_neg,norm_inv] at h
  norm_num at h
  nlinarith
end Symbol
end
end MandelbrotArea.Faber
