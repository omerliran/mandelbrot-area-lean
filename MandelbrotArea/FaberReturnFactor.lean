module

public import MandelbrotArea.FaberReturnShadow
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

public import Ray.Multibrot.PotentialLower
public import Mathlib.Analysis.Complex.JensenFormula

/-!
# Each exterior linear factor has at most one simple zero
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
open Periods (critical critical_entire critical_bound critical_eq)
open Real (log)
open Finset (range)
open Block Layers
open Profile
namespace Return
open Harmonic
open Dynamical
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal

open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

@[expose] public def linear (c z : ℂ) := pray 2 z - z*c

public lemma linear_at (c : ℂ) : linear c 0 = 1 := by simp [linear]
public lemma linear_value (u : z ≠ 0) (c : ℂ) : linear c z = z*(param z-c) := by
  rw [linear,param,mul_sub,mul_inv_cancel_left₀ u]

public lemma linear_analytic (c : ℂ) : AnalyticOnNhd ℂ (linear c) (ball 0 1) :=
  fun _ h ↦ (pray_analyticOnNhd _ h).sub (analyticAt_id.mul analyticAt_const)

public lemma zero_param (v : z ∈ ball (0:ℂ) 1) (h : linear c z = 0) :
    z ∈ punctured ∧ param z = c := by
  have e : z ≠ 0 := by
    rintro rfl
    rw [linear_at] at h
    exact one_ne_zero h
  rw [linear_value e] at h
  exact ⟨⟨v,e⟩,sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left e)⟩

public lemma simple (v : z ∈ ball (0:ℂ) 1) (h : linear c z = 0) :
    deriv (linear c) z ≠ 0 := by
  obtain ⟨m,y⟩ := zero_param v h
  have p : IsOpen punctured := isOpen_ball.sdiff isClosed_singleton
  have t := param_inj.deriv_ne_zero p m (param_analytic _ m)
  have E : linear c =ᶠ[𝓝 z] fun x ↦ x*(param x-c) :=
    (eventually_ne_nhds (show z ≠ 0 from m.2)).mono fun _ b ↦ linear_value b c
  have d := (hasDerivAt_id' z).fun_mul
    ((param_analytic _ m).differentiableAt.hasDerivAt.sub_const c)
  rw [E.deriv_eq,d.deriv,y,sub_self,mul_zero,zero_add]
  exact mul_ne_zero m.2 t

public lemma potential_param (u : z ∈ punctured) : potential 2 (param z) = ‖z‖ := by
  have t := parameter_norm u
  rw [height,multibrot_p,← Super.potential_eqn,f_0,← potential_coe] at t
  exact t

public lemma green_nonneg (c : ℂ) : 0 ≤ green c :=
  neg_nonneg.mpr (Real.log_nonpos potential_nonneg potential_le_one)

public lemma green_zero (u : c ∈ M) : green c = 0 := by
  rw [M_eq_multibrot] at u
  rw [green,potential_eq_one.mpr u,Real.log_one,neg_zero]
end Return
end
end MandelbrotArea.Faber
