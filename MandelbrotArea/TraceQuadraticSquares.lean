module

public import MandelbrotArea.TraceQuadraticPositive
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
# The slope and the minimum directional density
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

@[expose] public def velocity (f : P → ℝ) : ℂ :=
  ⟨-realPart f / (2*f (0,1)), -imagPart f / (2*f (0,1))⟩

@[expose] public def remainder (f : P → ℝ) := f (1,0) - f (0,1) * ‖velocity f‖^2

public lemma two_parts {f : P → ℝ} (p : ∀ e, 0 ≤ quadratic f e) :
    realPart f = -2 * f (0,1) * (velocity f).re ∧
    imagPart f = -2 * f (0,1) * (velocity f).im := by
  by_cases b : f (0,1) = 0
  · simpa [b] using vertical_null p b
  simp only [velocity]
  constructor <;> field_simp

public theorem squares {f : P → ℝ} (p : ∀ e, 0 ≤ quadratic f e) (e : P) :
    quadratic f e = ‖e.1‖^2 * remainder f + f (0,1) * ‖e.2-e.1 * velocity f‖^2 := by
  obtain ⟨a,b⟩ := two_parts p
  rw [quadratic,a,b,remainder]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

public lemma minimum {f : P → ℝ} (p : ∀ e, 0 ≤ quadratic f e) :
    0 ≤ remainder f := by
  have b := p (1,velocity f)
  rw [squares p] at b
  simpa using b

public theorem minor {f : P → ℝ} (p : ∀ e, 0 ≤ quadratic f e)
    (b : 0 ≤ f (0,1)) (w : ℂ) : remainder f ≤ quadratic f (1,w) := by
  rw [squares p]
  simp only [norm_one,one_pow,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg b (sq_nonneg _))
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
