module

public import MandelbrotArea.FaberRadicalUnique
public import MandelbrotArea.FaberRadicalBase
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
# A first-order recursion for the square-root Grunsky matrix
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
namespace Bernoulli
open Harmonic Exchange
open Real (circleAverage)
open Periods.RadialSum.TracePair.Rotation (cross)
open scoped ENNReal
variable {a t y : ℂ} {B F : ℂ → ℂ} {θ : ℝ} {q : ℕ}

open Hardy Lacunary
open Grunsky (plan canonical)
local notation "cf" => PowerSeries.coeff
local notation "PS" => PowerSeries ℂ
open PowerSeries
variable {U V W : PS}

public theorem advance (j : ℕ) :
    canonical base (2*(j+1)+1) =
      canonical base (2*j+1)-C (Hardy.entry j 0 0)*base*X^(2*j+2) := by
  have v : Hull base (2*j+1) (canonical base (2*j+1)) := model _ _ _
  rw [show 2*(j+1)+1=2*j+1+2 by omega]
  apply ((v.raise base_square).sub (last base (Hardy.entry j 0 0) (2*j+2))).canonical_eq base_zero
  intro i b
  rw [map_sub,coeff_mul_X_pow']
  by_cases h : 2*j+2 ≤ i
  · have e : i=2*j+2 := by omega
    subst i
    rw [ite_eq_left h,tsub_self,coeff_C_mul,coeff_zero_eq_constantCoeff_apply,base_zero,
      mul_one,baseline,show 2*j+1+(2*0+1)=2*j+2 by omega,sub_self,zero_pow (by omega)]
  rw [ite_eq_right h,sub_zero]
  by_cases t : i < 2*j+1
  · exact Grunsky.head base_zero t
  rw [show i=2*j+1 by omega,base_odd,zero_pow (by omega)]

public theorem next (j k : ℕ) :
    Hardy.entry (j+1) k 0 =
      Hardy.entry j (k+1) 0 - Hardy.entry j 0 0 * Hardy.entry 0 k 0 := by
  rw [baseline,advance,map_sub,baseline j (k+1),first_row]
  rw [show 2*j+1+(2*(k+1)+1)=2*(j+1)+1+(2*k+1) by omega]
  rw [show 2*(j+1)+1+(2*k+1)=2*(k+1)+(2*j+2) by omega,
    coeff_mul_X_pow,coeff_C_mul,base,coeff_expand_mul]
end Bernoulli
end
end MandelbrotArea.Faber
