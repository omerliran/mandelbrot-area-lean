module

public import MandelbrotArea.TraceSliceExterior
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

import Ray.Dynamics.Postcritical
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Uniformly approximating the Green function on a dynamical plane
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
namespace Slice
open Weak
open Green (expression profile curvature slope_at curvature_at smooth)
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {F : ℂ → ℂ} {φ ψ : ℂ → ℝ} {e p : ℂ}

open Julia Parapuzzle Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere ContDiff

/-- A regularization of the Green function, locally constant throughout
a neighborhood of the filled set. -/
@[expose] public def cap (c : ℂ) (m : ℕ) (z : ℂ) :=
  green c z + (m:ℝ)⁻¹ * profile ((2 * Julia.value c z ^ m)^2)

public theorem flat (h : c ∈ M) (hm : 0 < m) (p : z ∈ body c) :
    cap c m =ᶠ[𝓝 z] fun _ ↦ (m:ℝ)⁻¹ * Real.log 2 := by
  have A : Continuous (fun x ↦ 2 * Julia.value c x ^ m) :=
    continuous_const.mul ((Julia.value_cont c).pow m)
  have B : 1 < 2 * Julia.value c z ^ m := by rw [(body_iff h).mp p]; simp
  filter_upwards [A.continuousAt.eventually (lt_mem_nhds B)] with x hx
  have t : 1 < 2 * Julia.value c x ^ m := hx
  have v := Julia.value_pos c x
  have u := pow_pos v m
  have W : (m:ℝ) ≠ 0 := by positivity
  rw [cap,green,profile,ite_eq_right (by nlinarith : ¬(2 * Julia.value c x ^ m)^2 ≤ 1),
    Real.log_pow,Real.log_mul (by norm_num) u.ne',Real.log_pow]
  push_cast
  field_simp
  ring

public theorem uniform (c : ℂ) (m : ℕ) (z : ℂ) :
    |cap c m z - green c z| ≤ (m:ℝ)⁻¹ := by
  have A := Julia.value_pos c z
  have B := pow_le_one₀ A.le (Julia.value_le c z) (n:=m)
  have C := pow_pos A m
  have U : |profile ((2 * Julia.value c z ^ m)^2)| ≤ 1 := by
    unfold profile
    split_ifs with T
    · have : 0 ≤ (2 * Julia.value c z ^ m)^2 := sq_nonneg _
      generalize (2 * Julia.value c z ^ m)^2 = x at T this ⊢
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x-2)]
    rw [Real.log_pow]
    have L : 1 ≤ 2 * Julia.value c z ^ m := by nlinarith
    push_cast
    rw [abs_of_nonneg (by have := Real.log_nonneg L; positivity)]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * Julia.value c z ^ m)]
  rw [cap,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) U
end Slice
end Tube

end
end MandelbrotArea.Periods.Backward
