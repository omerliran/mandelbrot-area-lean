module

public import MandelbrotArea.TraceLandingMeasure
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

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# The vertical pair is the Laplacian of the fiber test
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
namespace Lift
open Compare
open Faber.Harmonic (angles)
open Weak Green Directional Fiber
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {B : ℝ≥0∞}

variable {μ τ : Space} {V : Family} {O : Set P} {C : ℝ≥0∞}

variable {φ ψ : P → ℝ} {p : P} {χ : ℂ → ℝ}

public lemma first (g : Differentiable ℝ φ) (c z e : ℂ) :
    Slice.direction e (fun x ↦ φ (c,x)) z = direction (0,e) φ (c,z) := by
  have D := (g (c,z)).hasFDerivAt.comp z
    (f:=fun x ↦ (c,x)) ((hasFDerivAt_const c z).prodMk (hasFDerivAt_id z))
  rw [Slice.direction,show (fun x ↦ φ (c,x)) = φ ∘ fun x ↦ (c,x) from rfl,D.fderiv]
  simp [direction]

public lemma second (g : ContDiff ℝ 2 φ) (c z e : ℂ) :
    Slice.second e (fun x ↦ φ (c,x)) z = Green.second (0,e) φ (c,z) := by
  have A : Slice.direction e (fun x ↦ φ (c,x)) = fun x ↦ direction (0,e) φ (c,x) :=
    funext fun x ↦ first (g.differentiable (by decide)) c x e
  rw [Slice.second,A]
  exact first ((Green.once g _).differentiable (by decide)) c z e

public theorem slice (g : ContDiff ℝ 2 φ) (c z : ℂ) :
    pair fiber φ (c,z) = Slice.lap (fun x ↦ φ (c,x)) z := by
  rw [Slice.lap,second g,second g,pair,fiber,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]

public lemma smooth (g : ContDiff ℝ 2 φ) (c : ℂ) :
    ContDiff ℝ 2 (fun x : ℂ ↦ φ (c,x)) :=
  g.comp (contDiff_const.prodMk contDiff_id)

public lemma compact (K : tsupport φ ⊆ box) (c : ℂ) :
    HasCompactSupport (fun z ↦ φ (c,z)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 4)
  intro z e
  exact (K (subset_tsupport φ (show (c,z) ∈ Function.support φ from e))).2
end Lift
end Tube

end
end MandelbrotArea.Periods.Backward
