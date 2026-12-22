module

public import MandelbrotArea.FaberExchangeEntry
public import MandelbrotArea.FaberReverseSlope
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
# Both exterior sequences as diagonals of the same Grunsky rows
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


/-- The same row supplies the logarithmic and exterior coefficients
for every dyadic multiple of 2j+1. -/
@[expose] public def diagonal (U : PS) (n j i : ℕ) : ℂ :=
  ∑ l ∈ range (i/shift n+1), cf (i-l*shift n) (U*table j l)

public lemma compress (U : PS) (n j i : ℕ) :
    cf i (U * cf (j+1+i/shift n) (Reverse.matrix n (i/shift n))) =
      -diagonal U n j i := by
  rw [matrix,mul_neg,map_neg,Finset.mul_sum,map_sum,diagonal]
  congr 1
  refine Finset.sum_congr rfl fun l h ↦ ?_
  have b : l*shift n ≤ i :=
    (Nat.le_div_iff_mul_le (shift_pos n)).mp (Nat.le_of_lt_succ (Finset.mem_range.mp h))
  rw [mul_comm (X^_),← mul_assoc,coeff_mul_X_pow',ite_eq_left b]

public theorem recover (n j : ℕ) (h : Form m U) (e : m+j+1=2^n+i) :
    cf (2^n*(2*j+1)+m) (speed*U) = -diagonal (speed*U) n j i :=
  (Reverse.reconstruction n j h e).trans (compress ..)

public theorem velocity (n j : ℕ) (e : j+1=2^n+i) :
    Symbol.slope (2^n*(2*j+1)) = -diagonal speed n j i :=
  (Reverse.log_coefficient n j e).trans (compress ..)

public theorem exterior (n j : ℕ) (e : j+2=2^n+i) :
    ((2^n*(2*j+1):ℕ):ℂ) * bcoeff 2 (2^n*(2*j+1)) =
      diagonal (speed*A) n j i := by
  have h := (Reverse.b_formula n j e).trans (compress ..)
  rwa [neg_mul,neg_inj] at h
end Exchange
end
end MandelbrotArea.Faber
