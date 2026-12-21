module

public import MandelbrotArea.TraceSlopeMinorant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.MeasureTheory.Measure.Portmanteau

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Positive combinations of finite directional measures
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Form
open Slope
open Weak Green Directional Fiber Compare
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {ε : ℝ} {e p a₁ a₂ a₃ a₄ : P} {I : Filter ℕ}

variable {ν : Measure P} {F : ℕ → Measure P} {J : Ultrafilter ℕ} {X Y : Set P}

/-- A positive linear combination, usable for measures, their
approximants and their densities relative to a common measure. -/
public inductive Term
  | direction (e : P)
  | plus (x y : Term)
  | times (r : ℝ≥0) (x : Term)

@[expose] public def value (f : P → ℝ) : Term → ℝ
  | .direction e => f e
  | .plus x y => value f x + value f y
  | .times r x => (r:ℝ) * value f x

@[expose] public def test (f : P → Space) : Term → Space
  | .direction e => f e
  | .plus x y => test f x + test f y
  | .times r x => r • test f x

public lemma value_nonneg (f : P → ℝ) (p : ∀ x, 0 ≤ f x) (T : Term) :
    0 ≤ value f T := by
  induction T with
  | direction e => exact p e
  | plus _ _ a b => exact add_nonneg a b
  | times r _ a => exact mul_nonneg r.coe_nonneg a

public lemma value_borel (f : P → P → ℝ) (p : ∀ e, Measurable (fun x ↦ f x e)) (T : Term) :
    Measurable (fun x ↦ value (f x) T) := by
  induction T with
  | direction e => exact p e
  | plus _ _ a b => exact a.add b
  | times _ _ a => exact measurable_const.mul a

public theorem transfer {f : ℕ → P → Space} {g : P → Space}
    (h : ∀ e, Tendsto (fun n ↦ f n e) I (𝓝 (g e))) (T : Term) :
    Tendsto (fun n ↦ test (f n) T) I (𝓝 (test g T)) := by
  induction T with
  | direction e => exact h e
  | plus _ _ a b => exact a.add b
  | times r _ a => exact a.const_smul r
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
