module

public import MandelbrotArea.TraceSliceCap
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
# A globally smooth cap with no interior Laplacian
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

@[expose] public def outer (c z : ℂ) := (Julia.coord c z)⁻¹
@[expose] public def power (c : ℂ) (m : ℕ) (z : ℂ) := 2 * Julia.coord c z ^ m

public lemma larger (c z : ℂ) : 1 ≤ ‖outer c z‖ := by
  rw [outer,norm_inv,coord_norm]
  exact (one_le_inv₀ (Julia.value_pos ..)).mpr (Julia.value_le ..)

public lemma outer_green (c : ℂ) : radial (outer c) = green c := by
  funext z
  have K := larger c z
  have B : profile (‖outer c z‖^2) = Real.log (‖outer c z‖^2) / 2 := by
    unfold profile
    split_ifs with L
    · rw [show ‖outer c z‖^2 = 1 by nlinarith,Real.log_one]
      norm_num
    rfl
  rw [radial,B,Real.log_pow,outer,norm_inv,coord_norm,Real.log_inv,green]
  push_cast
  ring

public theorem decomposition (c : ℂ) (m : ℕ) :
    cap c m = fun z ↦ radial (outer c) z + (m:ℝ)⁻¹ * radial (power c m) z := by
  rw [outer_green]
  funext z
  simp [cap,radial,power,norm_pow,coord_norm]

public lemma charts (h : c ∈ M) (l : z ∉ body c) (m : ℕ) :
    ContDiffAt ℂ 2 (outer c) z ∧ ContDiffAt ℂ 2 (power c m) z := by
  have U := analytic h l
  have V : Julia.coord c z ≠ 0 := norm_pos_iff.mp (by rw [coord_norm];exact Julia.value_pos ..)
  exact ⟨(U.inv V).contDiffAt,(analyticAt_const.mul (U.pow m)).contDiffAt⟩

public theorem regular_cap (h : c ∈ M) (hm : 0 < m) : ContDiff ℝ 2 (cap c m) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases l : z ∈ body c
  · exact contDiffAt_const.congr_of_eventuallyEq (flat h hm l)
  obtain ⟨A,B⟩ := charts h l m
  rw [decomposition]
  exact (regular A).add (contDiffAt_const.mul (regular B))

public theorem zero (h : c ∈ M) (hm : 0 < m) (l : z ∈ body c) :
    lap (cap c m) z = 0 := (same (flat h hm l)).trans (lap_const ..)
end Slice
end Tube

end
end MandelbrotArea.Periods.Backward
