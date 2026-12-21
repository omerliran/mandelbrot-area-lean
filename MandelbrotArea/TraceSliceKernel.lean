module

public import MandelbrotArea.TraceSliceCharts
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
# The exterior Laplacian in Böttcher coordinates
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

@[expose] public def kernel (m : ℕ) (r : ℝ) :=
  (m:ℝ)⁻¹ * (4 * max 0 (1 - (2 * r^m)^2) * (2 * (m * r^(m-1)))^2)

public theorem density (h : c ∈ M) (l : z ∉ body c) (m : ℕ) :
    lap (cap c m) z = (m:ℝ)⁻¹ *
      (4 * Weak.weight (power c m z) * ‖deriv (power c m) z‖^2) := by
  obtain ⟨A,B⟩ := charts h l m
  have U := larger c z
  have V : Weak.weight (outer c z) = 0 :=
    max_eq_left (by nlinarith)
  rw [decomposition,lap_sum (regular A) (regular B),lap_radial A,lap_radial B,
    V,mul_zero,zero_mul,zero_add]

public theorem transform (h : c ∈ M) (l : w ∈ ann) (m : ℕ) :
    ‖deriv (external c) w‖^2 * lap (cap c m) (external c w) = kernel m ‖w‖ := by
  have v : external c w ∉ body c := by
    rw [body_iff h,slice_value h l.1 l.2]
    exact l.2.ne
  have U := (((analytic h v).differentiableAt.hasDerivAt.fun_pow m).const_mul 2).deriv
  have A : deriv (power c m) (external c w) * deriv (external c) w =
      2 * (m * w^(m-1)) := by
    unfold power
    rw [U,inverse h l,mul_assoc,mul_assoc,derivative h l,mul_one]
  have B : ‖deriv (power c m) (external c w)‖^2 * ‖deriv (external c) w‖^2 =
      (2 * (m * ‖w‖^(m-1)))^2 := by
    rw [← mul_pow,← norm_mul,A]
    simp [norm_pow]
  have C : ‖power c m (external c w)‖ = 2 * ‖w‖^m := by
    simp [power,inverse h l,norm_pow]
  rw [density h v,Weak.weight,C,kernel,← B]
  ring
end Slice
end Tube

end
end MandelbrotArea.Periods.Backward
