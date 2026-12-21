module

public import MandelbrotArea.TraceFieldPush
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
# Testing the transformed slope without a division at the critical point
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
namespace Field
open Form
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

variable {φ ψ : P → ℝ} {G G' : ℕ → P → ℝ} {A₀ A₁ : P → ℝ} {d₀ : P → P}

public theorem positive_push (e : P) (n : ℕ) (g : Continuous φ) (K : HasCompactSupport φ)
    (y : ∀ p, 0 ≤ φ p) :
    (∫ p, portion (pull e p) (n+1) p * φ (next p)) ≤
      ∫ p, portion e n p * φ p := by
  let Y := fun p ↦ ENNReal.ofReal (portion e n p * φ p)
  have b : Measurable Y := ((continuous_portion e n).mul g).measurable.ennreal_ofReal
  have A : ∀ p, 0 ≤ portion e n p * φ p := fun p ↦ mul_nonneg (Directional.positive ..) (y p)
  have E (p : P) :
      portion (pull e p) (n+1) p * φ (next p) =
        ‖2*p.2‖^2 * ((2:ℝ)⁻¹ * (portion e n (next p) * φ (next p))) := by
    rw [chain]
    ring
  simp_rw [E]
  have C : Continuous (fun p : P ↦ ‖2*p.2‖^2 * ((2:ℝ)⁻¹ * (portion e n (next p) * φ (next p)))) :=
    ((continuous_const.mul continuous_snd).norm.pow 2).mul (continuous_const.mul
      (((continuous_portion e n).mul g).comp regular_next.continuous))
  have D := Green.integrable_mul (continuous_portion e n) g K
  rw [integral_eq_lintegral_of_nonneg_ae _ C.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall A) D.aestronglyMeasurable]
  · apply ENNReal.toReal_mono ((hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall A)).mp D.2).ne
    simp only [ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2⁻¹),ENNReal.ofReal_inv_of_pos
        (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_ofNat]
    exact push b
  exact Eventually.of_forall fun p ↦ mul_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (A _))

public theorem inequality (H : System μ V) (e : P) (g : ContDiff ℝ 2 φ)
    (K : tsupport φ ⊆ window) (y : ∀ p, 0 ≤ φ p) :
    (∫ p in Wide.domain, cost μ V (pull e) p * φ (next p) ∂vert V) ≤
      ∫ p in Wide.domain, cost μ V (fun _ ↦ e) p * φ p ∂vert V := by
  have A : tsupport (φ ∘ next) ⊆ window :=
    ((tsupport_comp_subset_preimage _ regular_next.continuous).trans
      (preimage_mono K)).trans back
  have X := (moving H (regular_pull e)).test (g.comp regular_next) A
  have Y := (moving H (d₀:=fun _ ↦ e) contDiff_const).test g K
  exact le_of_tendsto_of_tendsto' (X.comp (tendsto_add_atTop_nat 1)) Y
    (fun n ↦ positive_push e n g.continuous (Green.compact (K.trans inter_subset_left)) y)
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
