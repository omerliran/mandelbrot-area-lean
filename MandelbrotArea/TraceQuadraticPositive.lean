module

public import MandelbrotArea.TraceQuadraticPolarization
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
# Simultaneous positivity and the zero vertical density case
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

public lemma continuous_form (f : P → ℝ) : Continuous (quadratic f) := by
  unfold quadratic
  fun_prop

/-- Positivity holds off one null set simultaneously in all complex directions. -/
public theorem simultaneous (H : System μ V) :
    ∀ᵐ p ∂(μ : Measure P), ∀ e, 0 ≤ quadratic (qform μ V p) e := by
  let a := TopologicalSpace.denseSeq P
  have k : ∀ᵐ p ∂(μ : Measure P), ∀ n,
      qform μ V p (a n) = quadratic (qform μ V p) (a n) :=
    ae_all_iff.mpr fun n ↦ identity_density H (a n)
  have b : DenseRange a := TopologicalSpace.denseRange_denseSeq P
  filter_upwards [k] with p h e
  refine b.induction_on (p:=fun z ↦ 0 ≤ quadratic (qform μ V p) z) e
    (isClosed_le continuous_const (continuous_form _)) ?_
  intro n
  exact (qform_nn μ V p (a n)).trans_eq (h n)

public lemma first (f : P → ℝ) (w : ℂ) :
    quadratic f (1,w) =
      f (1,0) + ‖w‖^2 * f (0,1) + w.re * realPart f + w.im * imagPart f := by
  simp [quadratic]

public lemma eliminate (a b : ℝ) (g : ∀ t : ℝ, 0 ≤ a + t*b) : b = 0 := by
  by_contra e
  have y := g ((-a-1)/b)
  rw [div_mul_cancel₀ _ e] at y
  linarith

public theorem vertical_null {f : P → ℝ} (p : ∀ e, 0 ≤ quadratic f e)
    (b : f (0,1) = 0) : realPart f = 0 ∧ imagPart f = 0 := by
  constructor
  · apply eliminate (f (1,0))
    intro t
    simpa [first,b] using p (1,(t:ℂ))
  apply eliminate (f (1,0))
  intro t
  simpa [first,b] using p (1,(t:ℂ)*Complex.I)
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
