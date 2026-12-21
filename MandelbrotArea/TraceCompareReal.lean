module

public import MandelbrotArea.TraceCompareTrace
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

/-!
# Uniform real bounds on horizontal mass
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Compare
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

@[expose] public def squarePi := ((NNReal.pi:ℝ≥0∞)^2).toReal

public lemma squarePi_nonneg : 0 ≤ squarePi := ENNReal.toReal_nonneg

public lemma bounded (H : System μ V) (v : K ⊆ Wide.domain) :
    (horiz V).real K ≤ 32*squarePi := by
  have E := ((H.repr Directional.coord unit_coord).dominated K).trans
    ((measure_mono v).trans (Wide.size H.trace))
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,squarePi,measureReal_def,horiz]
    using ENNReal.toReal_mono (by finiteness) E

public theorem real_bound : ∀ᶠ h : ℕ in atTop, ∀ {μ : Space} {V : Family}, System μ V →
    ∀ {K : Set P}, K ⊆ Wide.domain →
      (horiz V).real K ≤ rate h * (vert V).real K + envelope h * squarePi := by
  filter_upwards [trace] with h W
  intro μ V H K k
  have F := W H k
  unfold small at F
  have Y := ENNReal.toReal_mono (by finiteness) F
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (rate_nonneg h),ENNReal.toReal_ofReal (envelope_pos h).le] at Y
  exact Y
end Compare
end Tube

end
end MandelbrotArea.Periods.Backward
