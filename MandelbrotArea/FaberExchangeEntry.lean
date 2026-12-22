module

public import MandelbrotArea.FaberExchangeEven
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
# The reconstruction kernel as one row of the Grunsky matrix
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


/-- Odd-by-odd part of the Grunsky matrix of the dynamical chart.
Each entry is itself a power series in the parameter coordinate. -/
@[expose] public def table (j l : ℕ) : PS :=
  cf ((2*j+1)+(2*l+1)) (canonical source (2*j+1))

public theorem entry (s : ℕ → PS) (j q : ℕ) :
    cf (j+1+q) (Reverse.fit q s) =
      -∑ i ∈ range (q+1), s i * table j (q-i) := by
  have k : cf ((2*j+1)+(2*q+1))
      (lift (Reverse.fit q s) * canonical source (2*j+1)) = 0 :=
    pair s _ q (2*j+1)
  rw [split _ _ (by omega)] at k
  have y : cf ((2*j+1)+(2*q+1)) (lift (Reverse.fit q s)) =
      cf (j+1+q) (Reverse.fit q s) := by
    rw [show (2*j+1)+(2*q+1) = 2*(j+1+q) by omega,even]
  rw [y,add_comm,← eq_neg_iff_add_eq_zero] at k
  refine k.trans (congrArg Neg.neg (Finset.sum_congr rfl ?_))
  intro i k
  have b := Nat.le_of_lt_succ (Finset.mem_range.mp k)
  rw [Reverse.fit_low _ b,table,
    show 2*j+1+(2*q+1)-2*i=2*j+1+(2*(q-i)+1) by omega]

public theorem matrix (n j q : ℕ) :
    cf (j+1+q) (Reverse.matrix n q) =
      -∑ l ∈ range (q+1), X^(l*shift n) * table j l := by
  rw [Reverse.matrix,entry]
  have h := Finset.sum_range_reflect (fun l ↦ X^(l*shift n)*table j l) (q+1)
  rw [Nat.add_sub_cancel] at h
  exact congrArg Neg.neg h
end Exchange
end
end MandelbrotArea.Faber
