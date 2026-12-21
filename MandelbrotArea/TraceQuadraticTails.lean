module

public import MandelbrotArea.TraceQuadraticHorizontal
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
# Power estimates for large slopes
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

public lemma two_bounds {x y C : ℝ} (d : 0 < C) (u : 0 ≤ x) (v : 0 ≤ y)
    (a : R^2 * y ≤ x) (b : x^258 ≤ C * y) :
    R^2 * x^257 ≤ C ∧ R^516 * y^257 ≤ C := by
  have T : R^2 * x^257 ≤ C := by
    rcases u.eq_or_lt with e|e
    · rw [← e,zero_pow (by decide : 257 ≠ 0),mul_zero]
      exact d.le
    apply le_of_mul_le_mul_right _ e
    rw [mul_assoc,← pow_succ]
    exact (mul_le_mul_of_nonneg_left b (sq_nonneg R)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left a d.le)
  refine ⟨T,le_trans ?_ T⟩
  rw [show 516 = 2 + 2*257 by decide,pow_add,pow_mul,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) v) a 257)
    (sq_nonneg _)

/-- The bounds yield powers strictly above two for the vertical tail
and strictly above zero for the horizontal tail. -/
public theorem tails :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Space} {V : Family}, System μ V →
      ∀ {K : Set P}, MeasurableSet K → K ⊆ Wide.domain →
      ∀ {R : ℝ}, 0 ≤ R → (∀ z ∈ K, R ≤ ‖slope μ V z‖) →
      R^2 * (horiz V).real K ^ 257 ≤ C ∧ R^516 * (vert V).real K ^ 257 ≤ C := by
  obtain ⟨C,u,r⟩ := Compare.power 258 1 (by decide) (by decide)
  refine ⟨C,u,?_⟩
  intro μ V H K b a R d w
  refine two_bounds u measureReal_nonneg measureReal_nonneg (tail_floor H b a d w) ?_
  simpa only [pow_one] using r H a
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
