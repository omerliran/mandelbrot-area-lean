module

public import MandelbrotArea.TraceDirectionalIntegrable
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
# Vanishing under continuous compactly supported weights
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

public lemma weighted_integrable (H : Limit μ) (D : (τ : Measure P) ≤ (μ : Measure P))
    (v : Continuous ψ) (K : HasCompactSupport ψ) (n : ℕ) :
    IntegrableOn (fun p ↦ Weak.error n p * ψ p) zone (τ : Measure P) := by
  obtain ⟨B,h⟩ := K.exists_bound_of_continuous v
  have A := (exterior_integrable H D n).norm.mul_const B
  refine A.mono' ((measurable_error n).mul v.measurable).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h p) (norm_nonneg _)

public theorem weighted (H : Limit μ) (D : (τ : Measure P) ≤ (μ : Measure P))
    (v : Continuous ψ) (K : HasCompactSupport ψ) :
    Tendsto (fun n ↦ ∫ p in zone, Weak.error n p * ψ p ∂(τ : Measure P))
      atTop (𝓝 0) := by
  obtain ⟨B,h⟩ := K.exists_bound_of_continuous v
  have A := (exterior_norm H D).mul_const B
  rw [zero_mul] at A
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_zero_right]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) A
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((exterior_integrable H D n).abs.mul_const _)
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h p) (abs_nonneg _)

@[expose] public def coord : P := (1,0)
@[expose] public def fiber : P := (0,1)
@[expose] public def diag : P := (1,1)
@[expose] public def twist : P := (1,Complex.I)

public lemma unit_coord : ‖coord‖ ≤ 1 := by simp [coord,Prod.norm_def]
public lemma unit_fiber : ‖fiber‖ ≤ 1 := by simp [fiber,Prod.norm_def]
public lemma unit_diag : ‖diag‖ ≤ 1 := by simp [diag,Prod.norm_def]
public lemma unit_twist : ‖twist‖ ≤ 1 := by simp [twist,Prod.norm_def]
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
