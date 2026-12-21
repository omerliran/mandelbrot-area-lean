module

public import MandelbrotArea.TraceWideIntegrals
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

/-!
# Finite pullback mass on a tube with the open tests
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ}

public theorem fiberwise (b : MeasurableSet S) (a : Measurable f) (h : ℕ)
    (g : ℂ → ℂ → ℝ≥0∞) (k : Measurable (uncurry g)) :
    (∫⁻ x in near S f (radius h) ∩ Good h, uncurry g x ∂(volume.prod volume)) =
       ∫⁻ c in S, ∫⁻ z in patch c (f c) h, g c z := by
  have D := (near_borel b a (radius h)).inter (good_open h).measurableSet
  rw [← lintegral_indicator D,lintegral_prod _ (k.indicator D).aemeasurable,
    ← lintegral_indicator b]
  apply lintegral_congr
  intro c
  by_cases l : c ∈ S
  · rw [indicator_of_mem l,← lintegral_indicator (patch_borel ..)]
    apply lintegral_congr
    intro z
    simp [Set.indicator,near,l,mem_ball,patch]
  simp [Set.indicator,near,l]

public theorem both (b : MeasurableSet S) (e : ∀ c ∈ S, ‖c‖ ≤ 3)
    (l : depth h ≤ n) (a : Measurable f) :
    mass n (near S f (radius h) ∩ Good h) ≤
      2 * (ENNReal.ofReal (envelope h) * NNReal.pi ^ 2) := by
  rw [mass,withDensity_apply _ ((near_borel b a _).inter (good_open h).measurableSet)]
  simp only [field]
  rw [lintegral_const_mul' _ _ (by finiteness),
    lintegral_add_left (measurable_param n),fiberwise b a _ _ (measurable_param n),
    fiberwise b a _ _ (measurable_phase n)]
  apply le_trans (mul_le_mul_right (add_le_add (tube e l f)
    (phase_tube e l f)) _)
  rw [mul_assoc,← mul_add,ENNReal.inv_mul_cancel_left (by positivity) (by finiteness),
    two_mul]
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
