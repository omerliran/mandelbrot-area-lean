module

public import MandelbrotArea.TraceFieldPartition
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

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The dynamical recurrence for the limiting slope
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

public theorem angular_next : ∀ᵐ p ∂Lift.angular, next p ∈ patch := by
  have B : MeasurableSet (next ⁻¹' patch) :=
    patch_open.measurableSet.preimage regular_next.continuous.measurable
  unfold Lift.angular
  refine (ae_map_iff Lift.measurable_endpoint.aemeasurable B).mpr ?_
  unfold Lift.rays
  refine (Measure.ae_prod_iff_ae_ae (Lift.measurable_endpoint B)).mpr ?_
  filter_upwards [ae_restrict_mem M_measurable] with c h
  filter_upwards [Shore.landing h] with θ v
  have D : ‖quad c (Shore.land c θ)‖ ≤ 2 := (Shore.belongs h v).1 1
  have A : ‖c‖ ≤ 2 := critical_bound h 0
  exact ⟨mem_ball_zero_iff.mpr (A.trans_lt (by norm_num : (2:ℝ) < 5/2)),
    mem_ball_zero_iff.mpr (D.trans_lt (by norm_num : (2:ℝ) < 3))⟩

public lemma next_mem (H : System μ V) :
    ∀ᵐ p ∂(vert V).restrict Lift.over, next p ∈ patch := by
  have D := angular_next
  rw [Lift.law H,ae_iff,Measure.smul_apply,smul_eq_mul,mul_eq_zero] at D
  exact ae_iff.mpr (D.resolve_left (by norm_num))

/-- The slope satisfies the differentiated iteration equation
almost everywhere above the closed Mandelbrot set. -/
public theorem recurrence (H : System μ V) :
    ∀ᵐ p ∂(vert V).restrict Lift.over,
      Form.slope μ V (next p) = 1 + 2*p.2*Form.slope μ V p := by
  have h := (lintegral_eq_zero_iff' (defect_borel μ V).aemeasurable).mp (zero H)
  rw [Filter.EventuallyEq,ae_restrict_iff'
    (patch_open.measurableSet.preimage regular_next.continuous.measurable)] at h
  filter_upwards [ae_restrict_of_ae h,next_mem H] with p u t
  have v := u t
  change ENNReal.ofReal (‖Form.slope μ V (next p)-predicted μ V p‖^2) = 0 at v
  have a := le_antisymm (ENNReal.ofReal_eq_zero.mp v) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp a))

public theorem angular_recurrence (H : System μ V) :
    ∀ᵐ x ∂Lift.rays, Form.slope μ V (next (Lift.endpoint x)) =
      1 + 2 * Shore.land x.1 x.2 * Lift.slope μ V x := by
  have A := Measure.ae_smul_measure (recurrence H) (8:ℝ≥0∞)
  rw [← Lift.law H] at A
  exact ae_of_ae_map Lift.measurable_endpoint.aemeasurable A
end Field
end Tube

end
end MandelbrotArea.Periods.Backward
