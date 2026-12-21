module

public import MandelbrotArea.TraceQuadraticEvaluate
public import MandelbrotArea.TraceQuadraticDensities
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
# Preserving signed relations by subtracting positive combinations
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

/-- Represent a real combination as the difference of two positive
combinations, so that uniqueness of weak limits suffices. -/
@[expose] public def linear (A : (P → ℝ) → ℝ) :=
  ∃ X Y : Term, ∀ f, A f = value f X - value f Y

variable {D E : (P → ℝ) → ℝ}

public lemma linear_dir (e : P) : linear (fun f ↦ f e) := by
  refine ⟨.direction e,.times 0 (.direction e),fun f ↦ ?_⟩
  simp [value]

public lemma linear_plus (a : linear D) (b : linear E) :
    linear (fun f ↦ D f + E f) := by
  obtain ⟨p,q,d⟩ := a
  obtain ⟨r,s,e⟩ := b
  refine ⟨.plus p r,.plus q s,fun f ↦ ?_⟩
  dsimp only
  rw [value,value,d,e]
  ring

public lemma linear_minus (a : linear D) (b : linear E) :
    linear (fun f ↦ D f - E f) := by
  obtain ⟨p,q,d⟩ := a
  obtain ⟨r,s,e⟩ := b
  refine ⟨.plus p s,.plus q r,fun f ↦ ?_⟩
  dsimp only
  rw [value,value,d,e]
  ring

public lemma linear_mul (r : ℝ) (a : linear D) :
    linear (fun f ↦ r * D f) := by
  obtain ⟨p,q,d⟩ := a
  rcases le_total 0 r with b|b
  · refine ⟨.times ⟨r,b⟩ p,.times ⟨r,b⟩ q,fun f ↦ ?_⟩
    change r * D f = r * value f p - r * value f q
    rw [d,mul_sub]
  refine ⟨.times ⟨-r,neg_nonneg.mpr b⟩ q,.times ⟨-r,neg_nonneg.mpr b⟩ p,fun f ↦ ?_⟩
  change r * D f = -r * value f q - -r * value f p
  rw [d]
  ring

public theorem lift_zero (H : System μ V) (a : linear D) (b : ∀ n p, D (raw n p) = 0) :
    ∀ᵐ p ∂(μ : Measure P), D (qform μ V p) = 0 := by
  obtain ⟨X,Y,z⟩ := a
  have y := preserve H X Y (fun n p ↦ sub_eq_zero.mp ((z _).symm.trans (b n p)))
  filter_upwards [test_density μ V X,test_density μ V Y] with p u v
  rw [z,← u,← v,y,sub_self]
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
