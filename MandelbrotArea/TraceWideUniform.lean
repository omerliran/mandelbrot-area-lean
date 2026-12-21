module

public import MandelbrotArea.TraceWideLog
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

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Uniform error for arbitrary measurable graphs and all critical iterates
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

open Weak
variable {μ : Space}

public lemma size (H : Limit μ) :
    (μ : Measure (ℂ × ℂ)) domain ≤ 32*(NNReal.pi:ℝ≥0∞)^2 := by
  obtain ⟨L,l,_,t⟩ := H.cluster
  apply open_bound domain_open t
  apply Eventually.of_forall
  intro n
  rw [model_eq]
  exact (measure_mono (subset_univ _)).trans (approx_bound n)

/-- Uniform even when the moving target is unbounded. -/
public theorem potential :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {μ : Space}, Limit μ → ∀ {f : ℂ → ℂ}, Measurable f →
      (∫⁻ x in domain, ENNReal.ofReal |Real.log (gap f x) - green x.1 (f x.1)|
        ∂(μ : Measure (ℂ × ℂ))) ≤ B := by
  obtain ⟨h,A,U⟩ := (truncate.and (ENNReal.tendsto_nhds_zero.mp tail_zero 1 one_pos)).exists
  obtain ⟨C,M⟩ := uniform_kernel h
  refine ⟨ENNReal.ofReal C * (32*(NNReal.pi:ℝ≥0∞)^2)+1,by finiteness,?_⟩
  intro μ H f v
  have I : (∫⁻ _ in domain, ENNReal.ofReal C ∂(μ : Measure (ℂ × ℂ))) ≤
      ENNReal.ofReal C * (32*(NNReal.pi:ℝ≥0∞)^2) := by
    rw [setLIntegral_const]
    exact mul_le_mul_right (size H) _
  refine le_trans ?_ (add_le_add I ((A H v).trans U))
  rw [← lintegral_add_left measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (supported H)] with x p
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have K := M x p (f x.1)
  rw [kernel,Real.log_mul (lt_max_of_lt_left (positive h)).ne' (Julia.value_pos ..).ne'] at K
  refine (abs_sub_le _ (Real.log (max (radius h) (gap f x))) _).trans ?_
  rw [add_comm,green,sub_neg_eq_add]
  exact add_le_add K le_rfl

/-- A single finite bound for the full logarithmic error on the
parameter disk, with no normalization by the degree. -/
public theorem critical_error :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {μ : Space}, Limit μ → ∀ n : ℕ,
      (∫⁻ x in domain, ENNReal.ofReal |Weak.error n x|
        ∂(μ : Measure (ℂ × ℂ))) ≤ B := by
  obtain ⟨B,q,A⟩ := potential
  refine ⟨B,q,?_⟩
  intro μ H n
  simp only [Weak.error,← Weak.diagonal]
  exact A H (critical_continuous n).measurable
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
