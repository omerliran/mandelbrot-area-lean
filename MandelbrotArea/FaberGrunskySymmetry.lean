module

public import MandelbrotArea.FaberGrunskyZero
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
# Grunsky symmetry by formal residue cancellation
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

public theorem endpoints (e : constantCoeff A₁ = 1) (p : 0 < d) (q : 0 < m) :
    cf (d+m) (diffAt d (canonical A₁ d) * canonical A₁ m) =
      (d:𝕜)*cf (d+m) (canonical A₁ m) - (m:𝕜)*cf (d+m) (canonical A₁ d) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp only [diff_coeff,first e p,first e q,Nat.sub_self,Nat.sub_zero,
      Nat.cast_zero,Nat.cast_add]
    ring
  intro i h v
  have t := Finset.mem_range.mp h
  rw [diff_coeff]
  rcases lt_trichotomy i d with b|b|b
  · rw [head e b,zero_pow v,mul_zero,zero_mul]
  · rw [b,sub_self,zero_mul,zero_mul]
  · rw [head e (show d+m-i < m by omega),zero_pow (by omega : d+m-i ≠ 0),mul_zero]

public theorem symmetry [IsDomain 𝕜] [CharZero 𝕜]
    (e : constantCoeff A₁ = 1) (p : 0 < d) (q : 0 < m) :
    (m:𝕜)*cf (d+m) (canonical A₁ d) = (d:𝕜)*cf (m+d) (canonical A₁ m) := by
  have t := residue_zero A₁ d m
  rw [endpoints e p q,sub_eq_zero] at t
  rwa [Nat.add_comm m d,eq_comm]
end Grunsky
end
end MandelbrotArea.Faber
