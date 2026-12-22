module

public import MandelbrotArea.FaberReverseExterior
public import MandelbrotArea.FaberGrunskyArea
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
# The reverse reconstruction kernel annihilates every matched polynomial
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


/-- Return to the ordinary Laurent exponent, before the use of odd degrees. -/
public abbrev lift := PowerSeries.expand (R:=PS) 2 (by decide)
@[expose] public def source : PP := lift Reverse.row

public lemma even (D : PP) (i : ℕ) : cf (2*i) (lift D) = cf i D :=
  coeff_expand_mul 2 (by decide) D i

public lemma odd (D : PP) (i : ℕ) : cf (2*i+1) (lift D) = 0 :=
  coeff_expand_of_not_dvd 2 (by decide) _ (by omega)

public lemma origin : constantCoeff source = 1 := by
  rw [source,lift,constantCoeff_expand,Reverse.row_zero]

public theorem gap (s : ℕ → PS) (q d : ℕ) :
    cf (d+(2*q+1)) (lift (Reverse.fit q s)*source^d) = 0 := by
  rw [source,← map_pow,← map_mul]
  by_cases h : 2 ∣ d
  · exact coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
  obtain ⟨j,rfl⟩ : ∃ j, d = 2*j+1 := ⟨d/2,by omega⟩
  rw [show 2*j+1+(2*q+1)=2*(j+1+q) by omega,even,Reverse.fit_gap]

public theorem pair (s t : ℕ → PS) (q d : ℕ) :
    cf (d+(2*q+1)) (lift (Reverse.fit q s) * plan source d t) = 0 := by
  induction d generalizing t with
  | zero => simp [plan]
  | succ d ih =>
    rw [plan,mul_add,map_add,mul_left_comm _ (C _),coeff_C_mul,gap,mul_zero,zero_add,
      ← mul_assoc,show d+1+(2*q+1) = d+(2*q+1)+1 by omega,show Y = Y^1 from (pow_one _).symm,coeff_mul_X_pow,ih]
end Exchange
end
end MandelbrotArea.Faber
