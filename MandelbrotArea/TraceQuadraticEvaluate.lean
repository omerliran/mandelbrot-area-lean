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
# Lifting pointwise quadratic identities to measures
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

@[expose] public def raw (n : ℕ) (p : P) (e : P) := portion e n p

public theorem evaluate (n : ℕ) (T : Term) (b : MeasurableSet K) :
    (test (source n) T : Measure P) K =
      ∫⁻ p in K ∩ box, ENNReal.ofReal (value (raw n p) T) := by
  have d p := value_nonneg (raw n p) (fun e ↦ positive e n p)
  have g (Z) := (value_borel (raw n) (fun e ↦ (continuous_portion e n).measurable) Z).ennreal_ofReal
  induction T with
  | direction e => rw [test,source_eq,sequence_apply _ _ b]; rfl
  | plus x y a u =>
    rw [test,FiniteMeasure.toMeasure_add,Measure.add_apply,a,u,← lintegral_add_left (g x)]
    refine lintegral_congr fun p ↦ ?_
    rw [value,ENNReal.ofReal_add (d _ _) (d _ _)]
  | times r x a =>
    rw [test,FiniteMeasure.toMeasure_smul,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,a,
      ← lintegral_const_mul _ (g x)]
    refine lintegral_congr fun p ↦ ?_
    rw [value,ENNReal.ofReal_mul r.coe_nonneg,ENNReal.ofReal_coe_nnreal]

public theorem preserve (H : System μ V) (X Y : Term)
    (g : ∀ n p, value (raw n p) X = value (raw n p) Y) :
    test (result V) X = test (result V) Y := by
  obtain ⟨I,l,_,_,u⟩ := H.joint
  have e (n) : test (source n) X = test (source n) Y := by
    apply FiniteMeasure.toMeasure_injective
    ext s b
    rw [evaluate _ _ b,evaluate _ _ b]
    exact lintegral_congr fun p ↦ by rw [g]
  have v := converge u X
  simp_rw [e] at v
  exact tendsto_nhds_unique v (converge u Y)
end Form
end Tube

end
end MandelbrotArea.Periods.Backward
