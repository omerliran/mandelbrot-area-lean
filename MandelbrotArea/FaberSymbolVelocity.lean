module

public import MandelbrotArea.FaberSymbolArea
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

/-!
# The logarithmic velocity of the parameter map
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Faber
noncomputable section

variable {f g h u v P Q : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c : ℂ} {R r s : ℝ} {S : Set ℂ}

open Complex (I)
variable {x : ℝ × ℝ} {A : ℂ →L[ℝ] ℂ}

open Passage Periods.RadialSum.Affine.Quadratic.Reciprocal.Moments.Inversion

variable {ρ : ℕ → ℝ}
open Periods.RadialSum.Affine.Quadratic (coefficient_scale)
open Periods.RadialSum.Affine.Quadratic.Reciprocal (energy_series energy)
open Periods (critical critical_entire)
open Finset (range)
open Block Layers
open Profile
namespace Symbol
open Dynamical Shifts
open Periods.Distortion (annulus polar_integrable)
open scoped ENNReal


variable {a t y : ℂ} {p : ℝ} {B : ℂ → ℂ}

open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)

variable {θ : ℝ}

open Periods.RadialSum.LogMean (Schur)

@[expose] public def velocityC (z : ℂ) := 1 - z*quotient z

public lemma velocityC_analytic : AnalyticOnNhd ℂ velocityC (ball 0 1) :=
  fun z h ↦ analyticAt_const.sub (analyticAt_id.mul (quotient_analytic z h))

public lemma slope_coeff (k : ℕ) : coeff velocityC k = slope k := by
  cases k with
  | zero => simp [Reversion.zero,slope,velocityC]
  | succ k =>
    have e : velocityC = fun z ↦ 1 - z^1*quotient z := by
      funext z;rw [velocityC,pow_one]
    have a := quotient_analytic _ (mem_ball_self one_pos)
    have b : AnalyticAt ℂ (fun z ↦ z^1*quotient z) 0 := (analyticAt_id.pow 1).fun_mul a
    rw [e,coeff_difference analyticAt_const b,coeff_shift a,ite_eq_left (by omega),
      Nat.add_sub_cancel,slope]
    have l : coeff (fun _ ↦ (1:ℂ)) (k+1) = 0 := by
      simp [coeff,iteratedDeriv_const]
    rw [l,zero_sub]

public lemma velocityC_eq (u : z ∈ punctured) :
    velocityC z = -z*deriv param z / param z := by
  have e := ((hasDerivAt_id' z).inv (show z ≠ 0 from u.2)).mul
    (pray_analyticOnNhd (d:=2) z u.1).differentiableAt.hasDerivAt
  have a : deriv param z = -(1/z^2)*pray 2 z + z⁻¹*deriv (pray 2) z := by
    simpa only [neg_div] using! e.deriv
  have g : z ≠ 0 := u.2
  have h := pray_ne_zero (d:=2) u.1
  rw [a,param,velocityC,quotient,reciprocalC]
  field_simp
  ring
end Symbol
end
end MandelbrotArea.Faber
