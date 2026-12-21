module

public import MandelbrotArea.TraceQuadraticTails
public import MandelbrotArea.FaberHarmonicSaturation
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
# The planar Laplacian for a local holomorphic map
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

@[expose] public def direction (e : ℂ) (φ : ℂ → ℝ) (p : ℂ) :=
  fderiv ℝ φ p e

@[expose] public def second (e : ℂ) (φ : ℂ → ℝ) :=
  direction e (direction e φ)

@[expose] public def radial (F : ℂ → ℂ) (p : ℂ) := profile (‖F p‖^2)

public lemma regular (H : ContDiffAt ℂ 2 F p) : ContDiffAt ℝ 2 (radial F) p :=
  smooth.contDiffAt.comp p ((H.restrict_scalars ℝ).norm_sq ℝ)

public lemma first (H : ContDiffAt ℂ 2 F p) (e : ℂ) :
    direction e (radial F) p = Green.slope (‖F p‖^2) *
      (2 * Inner.inner ℝ (F p) (fderiv ℂ F p e)) := by
  have A := ((H.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ).norm_sq
  have B := ((slope_at _).comp_hasFDerivAt p A).fderiv
  change fderiv ℝ (profile ∘ fun x ↦ ‖F x‖ ^ 2) p e = _
  rw [B]
  simp [mul_add]

public lemma evaluate (H : ContDiffAt ℂ 2 F p) (e : ℂ) :
    second e (radial F) p =
      expression (F p) (fderiv ℂ F p e) (fderiv ℂ (fderiv ℂ F) p e e) := by
  have A := (H.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ
  have U := (curvature_at _).comp_hasFDerivAt p A.norm_sq
  have D : DifferentiableAt ℂ (fderiv ℂ F) p :=
    (H.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have V := A.inner ℝ ((D.hasFDerivAt.clm_apply (hasFDerivAt_const e p)).restrictScalars ℝ)
  have W := (U.mul (V.const_mul 2)).fderiv
  have E : direction e (radial F) =ᶠ[𝓝 p] fun x ↦ Green.slope (‖F x‖^2) *
      (2 * Inner.inner ℝ (F x) (fderiv ℂ F x e)) :=
    (H.eventually (by decide)).mono fun _ hx ↦ first hx e
  rw [second,direction,E.fderiv_eq]
  erw [W]
  simp [expression,fderivInnerCLM_apply,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

open Complex

@[expose] public def lap (φ : ℂ → ℝ) (p : ℂ) := second 1 φ p + second I φ p

public theorem lap_radial (H : ContDiffAt ℂ 2 F p) :
    lap (radial F) p = 4 * Weak.weight (F p) * ‖deriv F p‖^2 := by
  have A : fderiv ℂ (fderiv ℂ F) p (I • (1:ℂ)) (I • (1:ℂ)) =
      -fderiv ℂ (fderiv ℂ F) p 1 1 := by
    rw [map_smul,map_smul,smul_apply,smul_smul,I_mul_I,neg_one_smul]
  have T : I = I • (1:ℂ) := by simp
  rw [lap,evaluate H,evaluate H,T,A,map_smul,smul_eq_mul,Green.cancel]
  rfl
end Slice
end Tube

end
end MandelbrotArea.Periods.Backward
