module

public import MandelbrotArea.FaberGrunskyFit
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
# A common vanishing residue for every pair of constructed rows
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

variable [IsDomain 𝕜] [CharZero 𝕜]

public theorem vanishes_left (A : PowerSeries 𝕜) (s : ℕ → 𝕜) (d m : ℕ) :
    cf (d+m) (diffAt d (plan A d s)*A^m) = 0 := by
  induction d generalizing s with
  | zero => simp [plan,diffAt]
  | succ d ih =>
    rw [plan,diff_add,diff_mul,diff_shift,add_mul,mul_assoc (C _),map_add,
      coeff_C_mul,vanishes _ _ _ (by omega),mul_zero,zero_add,
      mul_right_comm _ X,show d+1+m=d+m+1 by omega,
      show X = (X:PowerSeries 𝕜)^1 from (pow_one _).symm,coeff_mul_X_pow,ih]

public theorem residue (A : PowerSeries 𝕜) (s t : ℕ → 𝕜) (d m : ℕ) :
    cf (d+m) (diffAt d (plan A d s)*plan A m t) = 0 := by
  induction m generalizing t with
  | zero => simp [plan]
  | succ m ih =>
    rw [plan,mul_add,map_add,mul_left_comm _ (C _),coeff_C_mul,
      vanishes_left,mul_zero,zero_add,← mul_assoc,← Nat.add_assoc,
      show X = (X:PowerSeries 𝕜)^1 from (pow_one _).symm,coeff_mul_X_pow,ih]

public lemma residue_zero (A : PowerSeries 𝕜) (d m : ℕ) :
    cf (d+m) (diffAt d (canonical A d) * canonical A m) = 0 :=
  residue ..
end Grunsky
end
end MandelbrotArea.Faber
