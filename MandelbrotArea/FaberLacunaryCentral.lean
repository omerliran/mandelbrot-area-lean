module

public import MandelbrotArea.FaberLacunaryForm
public import MandelbrotArea.FaberLacunaryMoment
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
# Vanishing of all central moments with a critical factor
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
namespace Lacunary
open Symbol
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

public lemma Form.central_mul (h : Form m U) (r : ℕ) (p : 0 < r) :
    cf (r+m) (speed*A^r*U) = 0 := by
  induction h generalizing r with
  | one => rw [mul_one,add_zero];exact central p
  | zero => rw [mul_zero,map_zero]
  | add _ _ s t => rw [mul_add,map_add,s r p,t r p,add_zero]
  | sub _ _ s t => rw [mul_sub,map_sub,s r p,t r p,sub_zero]
  | scale c _ s => rw [mul_left_comm,coeff_C_mul,s r p,mul_zero]
  | @left m U _ s =>
    rw [← mul_assoc,← Nat.add_assoc,show speed*A^r*U*X = speed*A^r*U*X^1 by rw [pow_one],
      coeff_mul_X_pow,s r p]
  | @right m U _ s =>
    rw [mul_comm U,← mul_assoc, mul_assoc speed,← pow_succ,show r+(m+1)=r+1+m by omega,
      s (r+1) (by omega)]

public lemma form_A : Form 1 A := by simpa using Form.one.right
public lemma form_X (r : ℕ) : Form r (X^r) := by
  have e : Form 1 X := by simpa using Form.one.left
  simpa using e.pow r

public lemma cascade_factor (n : ℕ) :
    ∃ p : ℕ, ∃ U, Form p U ∧ cascadeSeries n = U*A ∧ p+1=2^n := by
  induction n with
  | zero => exact ⟨0,1,.one,(one_mul A).symm,rfl⟩
  | succ n ih =>
    obtain ⟨p,U,h,b,c⟩ := ih
    have a : p + 1 + p = shift n := by have := shift_eq n;omega
    have v : Form (shift n) (U*A*U) := a ▸ (h.right.mul h)
    refine ⟨shift n,U*A*U+X^shift n,v.add (form_X _),?_,?_⟩
    · rw [series_step,b];ring
    rw [pow_succ];omega
end Lacunary
end
end MandelbrotArea.Faber
