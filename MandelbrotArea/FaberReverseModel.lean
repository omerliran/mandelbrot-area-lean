module

public import MandelbrotArea.FaberReverseLocal
public import MandelbrotArea.FaberReverseFit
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
# The same recurrence at the reduced offset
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
namespace Reverse
open Symbol Lacunary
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

@[expose] public def matrix (n q : ℕ) : PP :=
  fit q (fun i ↦ X^((q-i)*shift n))

@[expose] public def model (n a q : ℕ) (U : PS) (r t : ℕ) :=
  cf (q*shift n+a) (speed*U * cf r (matrix n q * row^t))

public lemma model_low (n a : ℕ) (U : PS) (h : j ≤ q) :
    model n a q U j 0 = actual n a U j 0 := by
  have y : q*shift n+a = j*shift n+a+(q-j)*shift n := by
    rw [add_right_comm,← add_mul,Nat.add_sub_of_le h]
  rw [model,actual,pow_zero,pow_zero,mul_one,mul_one,matrix,fit_low _ h,y,coeff_mul_X_pow]

public lemma model_gap (n a q : ℕ) (U : PS) (j : ℕ) :
    model n a q U (j+1+q) (2*j+1) = 0 := by
  rw [model,matrix,fit_gap,mul_zero,map_zero]

public lemma model_step (n a q : ℕ) (U : PS) (r t : ℕ) :
    model n a q U r (t+1) = ∑ i ∈ range (r+1), model n a q (U*layer i) (r-i) t := by
  rw [model,pow_succ,← mul_assoc,mul_comm _ row,PowerSeries.coeff_mul r row,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [model,row_coeff]
  simp only [mul_assoc]
end Reverse
end
end MandelbrotArea.Faber
