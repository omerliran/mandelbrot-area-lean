module

public import MandelbrotArea.FaberMirrorTypical
public import MandelbrotArea.FaberDyadic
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
# Constructing a polynomial with prescribed principal part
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

/-- The coefficients still to be matched after subtracting the degree d
monomial. -/
@[expose] public def update (f : ℂ → ℂ) (d : ℕ) (s : ℕ → ℂ) (i : ℕ) :=
  s (i+1) - s 0 * coeff (fun z ↦ f z ^ d) (i+1)

/-- Polynomial without constant term. -/
@[expose] public def poly (f : ℂ → ℂ) : ℕ → (ℕ → ℂ) → ℂ → ℂ
  | 0, _ => fun _ ↦ 0
  | d+1, s => fun z ↦ s 0 * z^(d+1) + poly f d (update f (d+1) s) z

/-- Its Laurent expansion with the pole cleared. -/
@[expose] public def front (f : ℂ → ℂ) : ℕ → (ℕ → ℂ) → ℂ → ℂ
  | 0, _ => fun _ ↦ 0
  | d+1, s => fun z ↦ s 0 * f z^(d+1) + z*front f d (update f (d+1) s) z

public lemma poly_entire (f : ℂ → ℂ) (d : ℕ) (s : ℕ → ℂ) (w : ℂ) :
    AnalyticAt ℂ (poly f d s) w := by
  induction d generalizing s with
  | zero => rw [poly]; exact analyticAt_const
  | succ d ih =>
    rw [poly]
    exact (analyticAt_const.mul (analyticAt_id.fun_pow _)).add (ih _)

public lemma front_analytic (a : AnalyticAt ℂ f w) (d : ℕ) (s : ℕ → ℂ) :
    AnalyticAt ℂ (front f d s) w := by
  induction d generalizing s with
  | zero => rw [front]; exact analyticAt_const
  | succ d ih =>
    rw [front]
    exact (analyticAt_const.mul (a.fun_pow _)).add (analyticAt_id.mul (ih _))

public theorem expression (h : f z = z*w) (d : ℕ) (s : ℕ → ℂ) :
    front f d s z = z^d*poly f d s w := by
  induction d generalizing s with
  | zero => simp [front,poly]
  | succ d ih =>
    simp only [front,poly,h,ih,mul_pow,pow_succ z]
    ring
end Grunsky
end
end MandelbrotArea.Faber
