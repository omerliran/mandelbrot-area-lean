module

public import MandelbrotArea.TraceGreenParts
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
# Evaluation on compactly supported test functions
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
namespace Green
open Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {φ ψ : P → ℝ} {e a p : P}

public lemma compact (K : tsupport ψ ⊆ box) : HasCompactSupport ψ :=
  .of_support_subset_isCompact compact_box ((subset_tsupport ψ).trans K)

public lemma second_support (e : P) (φ : P → ℝ) :
    tsupport (second e φ) ⊆ tsupport φ :=
  (tsupport_fderiv_apply_subset ℝ (f:=direction e φ) e).trans
    (tsupport_fderiv_apply_subset ℝ e)

public lemma lap_zero (K : tsupport ψ ⊆ box) (v : p ∉ box) :
    lap ψ p = 0 := by
  have E (e : P) : second e ψ p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun b ↦ v (K (second_support e ψ b)))
  simp only [lap,pair,E,add_zero]

public theorem test_density (K : tsupport ψ ⊆ box) (n : ℕ) :
    (∫ p, ψ p ∂(model n : Measure P)) = ∫ p, density n p * ψ p := by
  rw [model_eq,approx,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p w ↦ image_eq_zero_of_notMem_tsupport (fun v ↦ w (K v))),
    integral_withDensity_eq_integral_toReal_smul
      (continuous_density n).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nonnegative n _),smul_eq_mul]
  rfl

public theorem finite_test (g : ContDiff ℝ 2 ψ) (K : tsupport ψ ⊆ box) (n : ℕ) :
    (∫ p, approxGreen n p * lap ψ p) = 4 * ∫ p, ψ p ∂(model n : Measure P) := by
  rw [move_lap (smooth_approx n) g (compact K),test_density K,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun p ↦ by simp only [laplacian,mul_assoc]

public lemma weakly {μ : Space} {L : Filter ℕ} (w : Tendsto model L (𝓝 μ))
    (f : Continuous ψ) (K : tsupport ψ ⊆ box) :
    Tendsto (fun n ↦ ∫ p, ψ p ∂(model n : Measure P)) L
      (𝓝 (∫ p, ψ p ∂(μ : Measure P))) := by
  obtain ⟨B,A⟩ := (compact K).exists_bound_of_continuous f
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp w)
    (BoundedContinuousFunction.mkOfBound ⟨ψ,f⟩ (B+B) fun p q ↦
      (dist_le_norm_add_norm _ _).trans (add_le_add (A p) (A q)))
end Green
end Tube

end
end MandelbrotArea.Periods.Backward
