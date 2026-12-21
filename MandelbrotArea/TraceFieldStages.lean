module

public import MandelbrotArea.TraceLiftNorm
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
# Testing the full sequence of directional measures on the open window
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

/-- Tests stay away from the parameter boundary of the box. -/
@[expose] public def window := box ∩ Wide.domain

public structure Tested (V : Family) (G : ℕ → P → ℝ) (A : P → ℝ) : Prop where
  finite : ∀ {φ : P → ℝ}, ContDiff ℝ 2 φ → tsupport φ ⊆ window →
    ∀ n, Integrable (fun p ↦ G n p * φ p)
  limit : ∀ {φ : P → ℝ}, ContDiff ℝ 2 φ → tsupport φ ⊆ window →
    IntegrableOn (fun p ↦ A p * φ p) Wide.domain (vert V)
  test : ∀ {φ : P → ℝ}, ContDiff ℝ 2 φ → tsupport φ ⊆ window →
    Tendsto (fun n ↦ ∫ p, G n p * φ p) atTop
      (𝓝 (∫ p in Wide.domain, A p * φ p ∂vert V))

public lemma all_stages (H : System μ V) (u : ‖e‖ ≤ 1) (g : ContDiff ℝ 2 φ)
    (K : tsupport φ ⊆ box) :
    Tendsto (fun n ↦ ∫ p, portion e n p * φ p) atTop
      (𝓝 (∫ p, φ p ∂(V e u : Measure P))) := by
  have A := pairing_limit (continuous_pair g e) (fun _ v ↦ Directional.zero_off e K v)
  simp_rw [Directional.finite u g K,testing u K,(H.repr e u).test φ g K] at A
  have W := A.div_const 8
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0)] using W

@[expose] public def cost (μ : Space) (V : Family) (d : P → P) (p : P) :=
  ‖(d p).2-(d p).1*Form.slope μ V p‖^2

public lemma change (H : System μ V) (u : ‖e‖ ≤ 1) :
    ((V e u : Measure P).restrict Wide.domain) =
      ((vert V).restrict Wide.domain).withDensity (Form.normSquare μ V e) := by
  have L := Form.graph H e
  rw [← result_eq,agree H u] at L
  exact L
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
