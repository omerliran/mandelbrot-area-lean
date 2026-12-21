module

public import MandelbrotArea.TraceLiftGraph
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
# Square integrability and an angular tail bound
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

public theorem norm_law (H : System μ V) (b : MeasurableSet K) :
    (∫ x in endpoint ⁻¹' K, ‖slope μ V x‖^2 ∂rays) = 8 * (horiz V).real (K ∩ over) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((borel μ V).norm.pow_const _).aestronglyMeasurable,horizontal H b,
    ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  rfl

public theorem square_integrable (H : System μ V) : MemLp (slope μ V) 2 rays := by
  rw [memLp_two_iff_integrable_sq_norm (borel _ _).aestronglyMeasurable]
  refine ⟨((borel _ _).norm.pow_const _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
  have A := horizontal H MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_univ] at A
  rw [A]
  finiteness

public theorem angular_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Space} {V : Family}, System μ V → ∀ R : ℝ, 0 ≤ R →
      R^2 * (∫ x in {x | R ≤ ‖slope μ V x‖}, ‖slope μ V x‖^2 ∂rays)^257 ≤ C ∧
      R^516 * rays.real {x | R ≤ ‖slope μ V x‖}^257 ≤ C := by
  obtain ⟨C,b,u⟩ := Form.tails
  refine ⟨8^257*C,by positivity,?_⟩
  intro μ V H R h
  let K := {p | R ≤ ‖Form.slope μ V p‖}
  have t : MeasurableSet K := measurableSet_le measurable_const (Form.slope_borel _ _).norm
  have B := u H (t.inter measurable_over) (inter_subset_right.trans inside) h
    (fun _ x ↦ x.1)
  rw [show {x | R ≤ ‖slope μ V x‖} = endpoint ⁻¹' K from rfl,
    norm_law H t,transport H t,mul_pow,mul_pow,mul_left_comm,mul_left_comm (R^516)]
  exact ⟨mul_le_mul_of_nonneg_left B.1 (by positivity),mul_le_mul_of_nonneg_left B.2 (by positivity)⟩
end Lift
end Tube

end
end MandelbrotArea.Periods.Backward
