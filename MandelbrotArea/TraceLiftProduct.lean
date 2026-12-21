module

public import MandelbrotArea.TraceLiftRestriction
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
# From dynamical tests to the joint landing distribution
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
variable {ν : Measure P}

@[expose] public def rays : Measure (ℂ × ℝ) :=
  (volume.restrict M).prod (volume.restrict angles)

public lemma small : volume M < ∞ := by
  have W : IsCompact M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  exact W.measure_lt_top

public instance finite_rays : IsFiniteMeasure rays := by
  have : IsFiniteMeasure (volume.restrict M) := ⟨by rw [Measure.restrict_apply_univ]; exact small⟩
  unfold rays angles
  infer_instance

@[expose] public def endpoint (x : ℂ × ℝ) : P := (x.1,Shore.land x.1 x.2)
public lemma measurable_endpoint : Measurable endpoint :=
  measurable_fst.prodMk Shore.measurable_land

@[expose] public def angular := rays.map endpoint

public instance finite_angular : IsFiniteMeasure angular := by
  unfold angular
  infer_instance


public theorem image (g : Continuous φ) (K : tsupport φ ⊆ box) :
    (∫ p, φ p ∂angular) = ∫ c in M, ∫ θ in angles, φ (c,Shore.land c θ) := by
  have A : Integrable φ angular := g.integrable_of_hasCompactSupport (Green.compact K)
  have D := A.comp_measurable measurable_endpoint
  rw [angular,integral_map measurable_endpoint.aemeasurable g.aestronglyMeasurable]
  exact integral_prod _ D

public theorem smooth_test (H : System μ V) (g : ContDiff ℝ 2 φ) (K : tsupport φ ⊆ box) :
    (∫ p, φ p ∂angular) = 8 * ∫ p in over, φ p ∂vert V := by
  rw [image g.continuous K,← restriction H g K]
  have U : Integrable (fun p : P ↦ green p.1 p.2 * pair fiber φ p)
      ((volume : Measure ℂ).prod volume) :=
    Green.integrable_mul (φ:=fun p ↦ green p.1 p.2) continuous_green
      (continuous_pair g fiber) (compact_pair (Green.compact K) _)
  rw [over,show (volume : Measure P) = volume.prod volume from rfl,
    setIntegral_prod _ U.integrableOn]
  apply setIntegral_congr_fun M_measurable
  intro c h
  dsimp only
  rw [Measure.restrict_univ]
  simp_rw [slice g]
  exact (Shore.formula h (smooth g c) (compact K c)).symm
end Lift
end Tube

end
end MandelbrotArea.Periods.Backward
