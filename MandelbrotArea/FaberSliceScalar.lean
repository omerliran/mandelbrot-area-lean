module

public import MandelbrotArea.FaberSliceTest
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
# Projection onto the zero degree of the dynamical column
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

@[expose] public def echo (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ s, p i * (if i ≤ n then mean (n-i+1) else 0)

public lemma stream_base (i n : ℕ) :
    HasSum (fun k : ℕ ↦ (density k:ℂ)*stream i n k*conj (Hardy.entry 0 k 0))
      (-(if i ≤ n then mean (n-i+1) else 0)) := by
  by_cases t : i ≤ n
  · have h := (initial_pair (Nat.succ_pos (n-i))).mul_left ((π:ℂ)/2)
    have u : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    rw [← mul_assoc,show (π:ℂ)/2*(-2/π)= -1 by field_simp,neg_one_mul] at h
    rw [ite_eq_left t]
    refine h.congr_fun fun k ↦ ?_
    rw [stream,ite_eq_left t,density]
    push_cast
    ring
  simp [stream,t]

public theorem echo_sum (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :
    HasSum (fun k ↦ (density k:ℂ)*transform s p n k*conj (Hardy.entry 0 k 0))
      (-echo s p n) := by
  have h := hasSum_sum (s:=s) fun i _ ↦ (stream_base i n).mul_left (p i)
  simp only [mul_neg,Finset.sum_neg_distrib] at h
  refine h.congr_fun fun k ↦ ?_
  rw [transform,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

public theorem echo_bound (s : Finset ℕ) (p : ℕ → ℂ) (n : ℕ) :
    ‖echo s p n‖^2 ≤ portion s p n * (π/2-1) := by
  simpa only [norm_neg] using schwarz density_nonneg (filtered_mass s p n)
    base_mass (echo_sum s p n)
end Slice
end
end MandelbrotArea.Faber
