module

public import MandelbrotArea.TraceFieldChain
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
# A degree-two change of variables for arbitrary nonnegative densities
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

public lemma two (c : ℂ) : Fiber.Bound (quad c) univ (fun _ ↦ (2:ℝ≥0∞)⁻¹) 1 := by
  have A : Valence (quad c) univ 2 := by simpa using in_phase c 1
  intro w I h
  have B : (I.card:ℝ≥0∞) ≤ 2 := by exact_mod_cast A w I h
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_left B _).trans_eq (ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

public lemma push {Y : P → ℝ≥0∞} (b : Measurable Y) :
    (∫⁻ p : P, ENNReal.ofReal (‖2*p.2‖^2) * ((2:ℝ≥0∞)⁻¹ * Y (next p))) ≤
      ∫⁻ p, Y p := by
  have d : Measurable (fun p : P ↦ ENNReal.ofReal (‖2*p.2‖^2) *
      ((2:ℝ≥0∞)⁻¹ * Y (next p))) :=
    ((measurable_const.mul measurable_snd).norm.pow_const _).ennreal_ofReal.mul
      (measurable_const.mul (b.comp regular_next.continuous.measurable))
  rw [show (volume : Measure P) = volume.prod volume from rfl,
    lintegral_prod _ d.aemeasurable,lintegral_prod _ b.aemeasurable]
  apply lintegral_mono
  intro c
  have A : ∀ z, AnalyticAt ℂ (quad c) z := fun _ ↦ (analyticAt_id.pow 2).add analyticAt_const
  have D := Fiber.weighted A MeasurableSet.univ measurable_const
    (show Measurable (fun w ↦ Y (c,w)) from b.comp (measurable_const.prodMk measurable_id))
    (two c)
  simpa only [Measure.restrict_univ,(quad_deriv _ _).deriv,jac,next,one_mul] using D
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
