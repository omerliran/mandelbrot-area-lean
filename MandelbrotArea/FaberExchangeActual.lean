module

public import MandelbrotArea.FaberExchangeNormalize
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

public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# The analytic table equals the actual fiber Grunsky matrix
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ}

open Passage

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Exchange
open Symbol Lacunary
open Grunsky (canonical plan lower head)
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

open PowerSeries
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
variable {U V W G H : PS} {u₀ v₀ : ℕ → PS} {p' q L t' : ℕ}

open Periods.Susceptibility (atOrigin origin_mul)
local notation "A" => cascadeSeries 0

local notation "PP" => PowerSeries PS
local notation "Y" => (PowerSeries.X : PP)
variable {Δ Λ Γ : PP} {r' s' t₂ l' a' : ℕ}


open Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion (punctured)

public lemma coordinates (c : ℂ) :
    chart (fun i ↦ polynomial i c) = atOrigin (Dynamical.numerator c) := by
  ext i
  rw [chart,coeff_expand,atOrigin,coeff_mk,coeff_mk,Dynamical.coefficients,Dynamical.stretch]
  rfl

public lemma raw (h : AnalyticAt ℂ f 0) (j l : ℕ) :
    Grunsky.matrix f (2*j+1) (2*l+1) =
      cf ((2*j+1)+(2*l+1)) (canonical (atOrigin f) (2*j+1)) := by
  rw [canonical,← Grunsky.origin_plan h,atOrigin,coeff_mk]
  rfl

public theorem plain_eq (c : ℂ) (j l : ℕ) :
    plain j l c = Grunsky.matrix (Dynamical.numerator c) (2*j+1) (2*l+1) := by
  have a : AnalyticAt ℂ (Dynamical.numerator c) 0 :=
    Dynamical.analytic (by rw [norm_zero]; exact Dynamical.height_pos c)
  rw [plain,block,coordinates,raw a]

public theorem normalized_eq (u : z ∈ punctured) (h : a^2 = z) (j l : ℕ) :
    normalized j l z = Grunsky.matrix (Dynamical.scale (param z) a) (2*j+1) (2*l+1) := by
  have k : ‖a‖ = Dynamical.height (param z) := by
    have b := Dynamical.parameter_norm u
    have r := congrArg norm h
    rw [norm_pow] at r
    exact (sq_eq_sq₀ (_root_.norm_nonneg a) (Dynamical.height_pos (param z)).le).mp
      (r.trans b.symm)
  have v := norm_pos_iff.mp (k.symm ▸ Dynamical.height_pos (param z) : 0 < ‖a‖)
  have w := Dynamical.scale_analytic v k.le 0 (mem_ball_self one_pos)
  have e : atOrigin (Dynamical.scale (param z) a) =
      rescale a (atOrigin (Dynamical.numerator (param z))) := by
    ext i
    rw [coeff_rescale,atOrigin,atOrigin,coeff_mk,coeff_mk,Dynamical.scale_coeff k.le,
      Dynamical.coefficients]
  rw [raw w,e,canonical_scale,coeff_rescale,(expands j l).relates z u,plain,block,coordinates,
    ← show a^(2*(j+l+1)) = z^(j+l+1) by rw [pow_mul,h],
    show 2*(j+l+1) = 2*j+1+(2*l+1) by omega]
end Exchange
end
end MandelbrotArea.Faber
