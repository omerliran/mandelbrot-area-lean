module

public import MandelbrotArea.TraceDirectionalTest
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

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Absolute integrability at every depth and convergence in norm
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
namespace Directional
open Weak Green
variable {μ τ : Space} {φ ψ : P → ℝ} {e a p : P}
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

public lemma measurable_error (n : ℕ) : Measurable (Weak.error n) :=
  (Real.measurable_log.comp
    (continuous_snd.dist ((critical_continuous n).comp continuous_fst)).measurable).sub
    (measurable_const.mul
      (continuous_green.comp (continuous_fst.prodMk continuous_fst)).measurable)

public lemma finite_error (H : Limit μ) (n : ℕ) :
    Weak.exterior μ n < ∞ := by
  obtain ⟨h,y,q⟩ := ((eventually_gt_atTop 0).and
    (tail_zero.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ∞ by simp)))).exists
  obtain ⟨C,B⟩ := uniform_kernel h
  refine lt_of_le_of_lt (separate H y n) (ENNReal.add_lt_top.mpr ⟨?_,q⟩)
  refine lt_of_le_of_lt (lintegral_mono_ae
    (g:=fun _ ↦ ENNReal.ofReal C) ?_) ?_
  · filter_upwards [ae_restrict_of_ae (supported H)] with p b
    exact ENNReal.ofReal_le_ofReal (B p b (critical n p.1))
  rw [setLIntegral_const]
  finiteness

public lemma exterior_integrable (H : Limit μ) (D : (τ : Measure P) ≤ (μ : Measure P))
    (n : ℕ) : IntegrableOn (Weak.error n) zone (τ : Measure P) := by
  apply Integrable.mono_measure _ (Measure.restrict_mono_measure D zone)
  refine ⟨(measurable_error _).aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  simpa only [Real.norm_eq_abs] using! finite_error H n

public lemma exterior_abs (D : (τ : Measure P) ≤ (μ : Measure P)) (n : ℕ) :
    (∫⁻ p in zone, ENNReal.ofReal |Weak.error n p| ∂(τ : Measure P)) ≤ Weak.exterior μ n :=
  lintegral_mono' (Measure.restrict_mono_measure D zone) le_rfl

public theorem exterior_norm (H : Limit μ) (D : (τ : Measure P) ≤ (μ : Measure P)) :
    Tendsto (fun n ↦ ∫ p in zone, |Weak.error n p| ∂(τ : Measure P)) atTop (𝓝 0) := by
  have T := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp (Weak.exterior_zero H)
  rw [ENNReal.toReal_zero] at T
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) T
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (continuous_abs.measurable.comp (measurable_error n)).aestronglyMeasurable]
  exact ENNReal.toReal_mono (finite_error H n).ne (exterior_abs D n)
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
