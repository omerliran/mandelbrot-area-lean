module

public import MandelbrotArea.FaberGrunskyUnit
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
# The Euler derivative for a series with a prescribed pole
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

/-- Minus the logarithmic-variable derivative after allowing a pole of order d. -/
@[expose] public def diffAt (d : ℕ) (A : PowerSeries 𝕜) :=
  C (d:𝕜) * A - derivative A * X

public lemma diff_coeff (A : PowerSeries 𝕜) (d i : ℕ) :
    cf i (diffAt d A) = ((d:𝕜)-i)*cf i A := by
  rw [diffAt,map_sub,coeff_C_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [show X = (X:PowerSeries 𝕜)^1 from (pow_one _).symm,coeff_mul_X_pow,
      coeff_derivative,Nat.cast_succ]
    ring

public lemma diff_add (d : ℕ) (A B : PowerSeries 𝕜) :
    diffAt d (A+B) = diffAt d A + diffAt d B := by
  ext i
  rw [map_add,diff_coeff,diff_coeff,diff_coeff,map_add,mul_add]

public lemma diff_mul (d : ℕ) (a : 𝕜) (A : PowerSeries 𝕜) :
    diffAt d (C a * A) = C a * diffAt d A := by
  ext i
  rw [diff_coeff,coeff_C_mul,coeff_C_mul,diff_coeff,mul_left_comm]

public lemma diff_shift (d : ℕ) (A : PowerSeries 𝕜) :
    diffAt (d+1) (A*X) = diffAt d A * X := by
  ext i
  rw [diff_coeff]
  cases i with
  | zero => simp
  | succ i =>
    rw [show X = (X:PowerSeries 𝕜)^1 from (pow_one _).symm,coeff_mul_X_pow,
      coeff_mul_X_pow,diff_coeff,Nat.cast_succ,Nat.cast_succ,add_sub_add_right_eq_sub]
end Grunsky
end
end MandelbrotArea.Faber
