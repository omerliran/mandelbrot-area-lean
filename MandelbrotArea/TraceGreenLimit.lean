module

public import MandelbrotArea.TraceGreenUniform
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
# The trace of the escape rate and its vanishing exterior error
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
namespace Green
open Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {φ ψ : P → ℝ} {μ : Space}

public theorem pairing_limit (v : Continuous ψ) (q : ∀ p ∉ box, ψ p = 0) :
    Tendsto (fun n ↦ ∫ p, approxGreen n p * ψ p)
      atTop (𝓝 (∫ p, green p.1 p.2 * ψ p)) := by
  have K : HasCompactSupport ψ := .of_support_subset_isCompact compact_box
    (fun p u ↦ Classical.byContradiction fun w ↦ (mem_support.mp u) (q p w))
  obtain ⟨C,_,A⟩ := uniform
  have M : Integrable ψ := v.integrable_of_hasCompactSupport K
  have T : Tendsto (fun n : ℕ ↦ ((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  have R := (T.mul_const C).mul_const (∫ p, ‖ψ p‖)
  rw [zero_mul,zero_mul] at R
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) R
  rw [dist_eq_norm,← integral_sub (integrable_mul (smooth_approx n).continuous v K)
    (integrable_mul (φ:=fun x ↦ green x.1 x.2) continuous_green v K),← integral_const_mul]
  apply norm_integral_le_of_norm_le (M.norm.const_mul _)
  refine Eventually.of_forall fun p ↦ ?_
  by_cases b : p ∈ box
  · rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (A n p b) (norm_nonneg _)
  simp [q p b]

/-- The distributional Laplacian of the escape rate in the
interior of the box. Its value is independent of the cluster point. -/
public theorem trace (H : Limit μ) (g : ContDiff ℝ 2 ψ) (K : tsupport ψ ⊆ box) :
    (∫ p, green p.1 p.2 * lap ψ p) = 4 * ∫ p, ψ p ∂(μ : Measure P) := by
  obtain ⟨L,l,u,w⟩ := H.cluster
  have T := (pairing_limit (continuous_lap g)
    (fun _ v ↦ lap_zero K v)).mono_left u
  simp_rw [finite_test g K] at T
  exact tendsto_nhds_unique T ((weakly w g.continuous K).const_mul _)

public theorem trace_witness :
    ∃ μ : Space, Limit μ ∧
      (∀ ψ : P → ℝ, ContDiff ℝ 2 ψ → tsupport ψ ⊆ box →
        (∫ p, green p.1 p.2 * lap ψ p) = 4 * ∫ p, ψ p ∂(μ : Measure P)) ∧
      Tendsto (Weak.exterior μ) atTop (𝓝 0) := by
  obtain ⟨μ,H⟩ := exists_limit
  exact ⟨μ,H,fun _ ↦ trace H,Weak.exterior_zero H⟩
end Green
end Tube

end
end MandelbrotArea.Periods.Backward
