module

public import MandelbrotArea.FaberHardyArray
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
# Increasing the degree in the square-root chart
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

/-- After clearing the pole, a polynomial in U/X of degree at most d
with vanishing constant term. -/
@[expose] public def Hull (U : PS) : ℕ → PS → Prop
  | 0,V => V=0
  | d+1,V => ∃ a : ℂ, ∃ W, Hull U d W ∧ V=C a*U^(d+1)+W*X

public lemma neutral (U : PS) (d : ℕ) : Hull U d 0 := by
  induction d with
  | zero => rw [Hull]
  | succ d h =>
    rw [Hull]
    exact ⟨0,0,h,by simp⟩

public lemma model (U : PS) (d : ℕ) (s : ℕ → ℂ) : Hull U d (plan U d s) := by
  induction d generalizing s with
  | zero => rw [Hull,plan]
  | succ d h =>
    rw [Hull,plan]
    exact ⟨_,_,h _,rfl⟩

public lemma Hull.sub (h : Hull U d V) (t : Hull U d W) : Hull U d (V-W) := by
  induction d generalizing V W with
  | zero =>
    rw [Hull] at h t ⊢
    simp [h,t]
  | succ d ih =>
    rw [Hull] at h t ⊢
    obtain ⟨a,A,h,rfl⟩ := h
    obtain ⟨b,B,t,rfl⟩ := t
    exact ⟨a-b,A-B,ih h t,by rw [map_sub]; ring⟩

public lemma Hull.mul (h : Hull U d V) : Hull U (d+1) (V*U) := by
  induction d generalizing V with
  | zero =>
    rw [Hull] at h
    rw [h,zero_mul]; exact neutral _ _
  | succ d ih =>
    rw [Hull] at h ⊢
    obtain ⟨a,A,h,rfl⟩ := h
    exact ⟨a,A*U,ih h,by rw [pow_succ U (d+1)]; ring⟩

public lemma Hull.shift (h : Hull U d V) : Hull U (d+1) (V*X) := by
  rw [Hull]
  exact ⟨0,V,h,by simp⟩

public lemma Hull.raise (h : Hull U d V) (t : U^2 = 1-X^2) : Hull U (d+2) V := by
  have b := h.mul.mul.sub ((neutral U (d+2)).sub h.shift.shift)
  rw [zero_sub,sub_neg_eq_add] at b
  convert b using 1
  rw [mul_assoc,mul_assoc,← sq,← sq,t]
  ring
end Bernoulli
end
end MandelbrotArea.Faber
