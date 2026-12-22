module

public import MandelbrotArea.FaberGrunskySymmetry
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

/-!
# The analytic matrix agrees with the formal construction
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
namespace Grunsky
open Periods.Parapuzzle Periods.Renorm Periods.Renorm.Julia Periods.Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff
open Dynamical
variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}
open Mirror
variable {s₀ t₀ : ℕ → ℂ}

open PowerSeries
open Periods.Susceptibility (atOrigin origin_mul)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
variable {U V W G H : PS}
variable {𝕜 : Type} [CommRing 𝕜] {A₁ A₂ A₃ : PowerSeries 𝕜}

public lemma origin_power (a : AnalyticAt ℂ f 0) (d : ℕ) :
    atOrigin (fun z ↦ f z ^ d) = (atOrigin f)^d := by
  induction d with
  | zero => simp only [pow_zero,Periods.Susceptibility.origin_one]
  | succ d ih =>
    simp only [pow_succ,origin_mul (a.fun_pow _) a,ih]

public theorem origin_plan (a : AnalyticAt ℂ f 0) (d : ℕ) (s : ℕ → ℂ) :
    atOrigin (front f d s) = plan (atOrigin f) d s := by
  induction d generalizing s with
  | zero =>
    ext i
    rw [front,plan,atOrigin,coeff_mk,map_zero]
    cases i with
    | zero => rw [Reversion.zero]
    | succ i => simp [MandelbrotArea.coeff]
  | succ d ih =>
    have h : lower (atOrigin f) (d+1) s = update f (d+1) s := by
      funext i
      rw [lower,update,← origin_power a,atOrigin,coeff_mk]
    ext i
    rw [plan,map_add,coeff_C_mul,h,← origin_power a,← ih]
    cases i with
    | zero =>
      simp only [atOrigin,coeff_mk,Reversion.zero,front,zero_mul,add_zero]
      simp
    | succ i =>
      rw [show X = (X:PS)^1 from (pow_one _).symm,coeff_mul_X_pow]
      simp only [atOrigin,coeff_mk,next a]

public theorem analytic_symmetry (a : AnalyticAt ℂ f 0) (v : f 0 = 1)
    (p : 0 < d) (q : 0 < m) :
    (m:ℂ)*matrix f d m = (d:ℂ)*matrix f m d := by
  have e : constantCoeff (atOrigin f) = 1 := by rw [atOrigin,constantCoeff_mk,Reversion.zero,v]
  have h := symmetry e p q
  rw [canonical,canonical,← origin_plan a,← origin_plan a,atOrigin,atOrigin,coeff_mk,coeff_mk] at h
  exact h
end Grunsky
end
end MandelbrotArea.Faber
