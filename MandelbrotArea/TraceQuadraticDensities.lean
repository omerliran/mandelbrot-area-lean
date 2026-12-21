module

public import MandelbrotArea.TraceQuadraticStage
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
# Radon-Nikodym densities for positive combinations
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

@[expose] public def qform (μ : Space) (V : Family) (p : P) (e : P) :=
  ((result V e : Measure P).rnDeriv (μ : Measure P) p).toReal

public lemma qform_nn (μ : Space) (V : Family) (p e : P) : 0 ≤ qform μ V p e :=
  ENNReal.toReal_nonneg

public lemma qform_measurable (μ : Space) (V : Family) (e : P) :
    Measurable (fun p ↦ qform μ V p e) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

public theorem test_density (μ : Space) (V : Family) (T : Term) :
    ∀ᵐ p ∂(μ : Measure P),
      ((test (result V) T : Measure P).rnDeriv (μ : Measure P) p).toReal =
        value (qform μ V p) T := by
  induction T with
  | direction e => exact Eventually.of_forall fun _ ↦ rfl
  | plus x y a b =>
    let X : Measure P := test (result V) x
    let Y : Measure P := test (result V) y
    filter_upwards [a,b,Measure.rnDeriv_add' X Y (μ : Measure P),
      X.rnDeriv_lt_top (μ : Measure P),Y.rnDeriv_lt_top (μ : Measure P)]
      with p i j k u v
    rw [value,test,FiniteMeasure.toMeasure_add,k,Pi.add_apply,ENNReal.toReal_add u.ne v.ne]
    exact congrArg₂ _ i j
  | times r x a =>
    filter_upwards [a,Measure.rnDeriv_smul_left' (test (result V) x : Measure P)
      (μ : Measure P) r] with p u v
    rw [value,test,FiniteMeasure.toMeasure_smul,v,Pi.smul_apply,ENNReal.smul_def,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.coe_toReal,u]
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
