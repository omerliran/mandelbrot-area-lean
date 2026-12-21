module

public import MandelbrotArea.TraceDirectionalDensity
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
# Positive directional Laplacians controlled by the common trace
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

@[expose] public def component {e : P} (u : ‖e‖ ≤ 1) (n : ℕ) : Space :=
  ⟨sequence e n,⟨lt_of_le_of_lt (dominated u n _) (measure_lt_top _ _)⟩⟩

public lemma continuous_portion (e : P) (n : ℕ) : Continuous (portion e n) :=
  (continuous_pair (smooth_approx n) e).div_const 8

public lemma testing (u : ‖e‖ ≤ 1) (K : tsupport ψ ⊆ box) (n : ℕ) :
    (∫ p, ψ p ∂(component u n : Measure P)) = ∫ p, portion e n p * ψ p := by
  change (∫ p, ψ p ∂sequence e n) = _
  rw [sequence,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p w ↦ image_eq_zero_of_notMem_tsupport (fun v ↦ w (K v))),
    integral_withDensity_eq_integral_toReal_smul
      (continuous_portion e n).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (positive e n _),smul_eq_mul]

public lemma finite (u : ‖e‖ ≤ 1) (g : ContDiff ℝ 2 ψ) (K : tsupport ψ ⊆ box) (n : ℕ) :
    (∫ p, approxGreen n p * pair e ψ p) = 8 * ∫ p, ψ p ∂(component u n : Measure P) := by
  rw [move_pair (smooth_approx n) g (Green.compact K) e,testing u K,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  simp only [portion]
  ring

public lemma zero_off (e : P) (K : tsupport ψ ⊆ box) (v : p ∉ box) :
    pair e ψ p = 0 := by
  have A (a : P) : second a ψ p = 0 :=
    image_eq_zero_of_notMem_tsupport (fun b ↦ v (K (second_support a ψ b)))
  rw [pair,A,A,add_zero]

/-- The normalization here uses one eighth of the directional
Laplacian, so product-norm unit directions include the diagonals. -/
public structure Represents (μ : Space) (e : P) (τ : Space) : Prop where
  dominated : (τ : Measure P) ≤ (μ : Measure P)
  test : ∀ ψ : P → ℝ, ContDiff ℝ 2 ψ → tsupport ψ ⊆ box →
    (∫ p, green p.1 p.2 * pair e ψ p) = 8 * ∫ p, ψ p ∂(τ : Measure P)

public theorem represents {U : Ultrafilter ℕ} (v : (U : Filter ℕ) ≤ atTop)
    (w : Tendsto model (U : Filter ℕ) (𝓝 μ)) (u : ‖e‖ ≤ 1) :
    ∃ τ : Space, Represents μ e τ ∧ Tendsto (component u) (U : Filter ℕ) (𝓝 τ) := by
  obtain ⟨τ,h,t⟩ := minor_limit w (component u) (dominated u)
  refine ⟨τ,⟨h,?_⟩,t⟩
  intro ψ g K
  have T := (pairing_limit (continuous_pair g e) (fun _ w ↦ zero_off e K w)).mono_left v
  simp_rw [finite u g K] at T
  obtain ⟨B,A⟩ := (Green.compact K).exists_bound_of_continuous g.continuous
  have W : Tendsto (fun n ↦ ∫ p, ψ p ∂(component u n : Measure P)) (U : Filter ℕ)
      (𝓝 (∫ p, ψ p ∂(τ : Measure P))) :=
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp t)
      (BoundedContinuousFunction.mkOfBound ⟨ψ,g.continuous⟩ (B+B) fun p q ↦
        (dist_le_norm_add_norm _ _).trans (add_le_add (A p) (A q)))
  exact tendsto_nhds_unique T (W.const_mul _)
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
