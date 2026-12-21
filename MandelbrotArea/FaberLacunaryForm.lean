module

public import MandelbrotArea.FaberLacunaryLog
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
# Homogeneous series in the two basic variables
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

/-- Homogeneous polynomials in X and the exterior series, with their degree. -/
public inductive Form : ℕ → PS → Prop
  | one : Form 0 1
  | zero (n : ℕ) : Form n 0
  | add {p : ℕ} {u v : PS} : Form p u → Form p v → Form p (u+v)
  | sub {p : ℕ} {u v : PS} : Form p u → Form p v → Form p (u-v)
  | scale {p : ℕ} {u : PS} (c : ℂ) : Form p u → Form p (C c * u)
  | left {p : ℕ} {u : PS} : Form p u → Form (p+1) (u*X)
  | right {p : ℕ} {u : PS} : Form p u → Form (p+1) (u*A)

public lemma Form.mul (h : Form m U) (e : Form n V) : Form (m+n) (U*V) := by
  induction e with
  | one => simpa using h
  | zero => rw [mul_zero];exact .zero _
  | add _ _ s t => rw [mul_add];exact s.add t
  | sub _ _ s t => rw [mul_sub];exact s.sub t
  | scale c _ s => rw [mul_left_comm];exact s.scale c
  | left _ s => rw [← mul_assoc,← Nat.add_assoc];exact s.left
  | right _ s => rw [← mul_assoc,← Nat.add_assoc];exact s.right

public lemma Form.sum {ι : Type} {u : ι → PS} {F : Finset ι}
    (h : ∀ i ∈ F, Form m (u i)) : Form m (∑ i ∈ F, u i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact .zero _
  | @insert i F b ih =>
    rw [Finset.sum_insert b]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j a ↦ h _ (Finset.mem_insert_of_mem a))

public lemma Form.pow (h : Form m U) (l : ℕ) : Form (m*l) (U^l) := by
  induction l with
  | zero => rw [Nat.mul_zero,pow_zero];exact .one
  | succ l ih => rw [Nat.mul_succ,pow_succ];exact ih.mul h
end Lacunary
end
end MandelbrotArea.Faber
