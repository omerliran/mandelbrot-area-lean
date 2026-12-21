module

public import MandelbrotArea.TraceQuadraticSlope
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
# The determinant vanishes almost everywhere in the joint space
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

public lemma dominated (H : System μ V) (w : ℂ) :
    (μ : Measure P).withDensity (extra μ V) ≤ limitMeasure V (1,w) := by
  rw [← result_eq,← result_density H]
  refine withDensity_mono ?_
  filter_upwards [simultaneous H,identity_density H (1,w)] with p a b
  exact ENNReal.ofReal_le_ofReal ((minor a (qform_nn ..) w).trans_eq b.symm)

public theorem no_remainder (H : System μ V) :
    ∀ᵐ p ∂(μ : Measure P).restrict Wide.domain, remainder (qform μ V p) = 0 := by
  let D := (μ : Measure P).withDensity (extra μ V)
  have d : D ≤ (result V (1,0) : Measure P) := by rw [result_eq]; exact dominated H 0
  have : IsFiniteMeasure D := isFiniteMeasure_of_le _ d
  have a := Slope.minorant H (ν:=D) (dominated H)
  unfold D at a
  rw [withDensity_apply _ Wide.domain_open.measurableSet,
    lintegral_eq_zero_iff (extra_borel μ V)] at a
  filter_upwards [a,ae_restrict_of_ae (simultaneous H)] with p z y
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp z) (minimum y)

/-- The same set of full trace measure works for the quadratic
form in all complex directions. -/
public theorem rank (H : System μ V) :
    ∀ᵐ p ∂(μ : Measure P).restrict Wide.domain, ∀ e : P,
      quadratic (qform μ V p) e = qform μ V p (0,1) * ‖e.2-e.1*slope μ V p‖^2 := by
  filter_upwards [no_remainder H,ae_restrict_of_ae (simultaneous H)] with p r a e
  rw [squares a,r,mul_zero,zero_add,slope]
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
