module

public import MandelbrotArea.TraceGreenProfile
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

/-!
# Real second derivatives along a complex direction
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

public abbrev P := ℂ × ℂ

variable {F : P → ℂ} {φ ψ : P → ℝ} {e a p : P}

@[expose] public def direction (e : P) (φ : P → ℝ) (p : P) :=
  fderiv ℝ φ p e

@[expose] public def second (e : P) (φ : P → ℝ) :=
  direction e (direction e φ)

@[expose] public def radial (F : P → ℂ) (p : P) := profile (‖F p‖^2)

public lemma regular (H : ContDiff ℂ 2 F) : ContDiff ℝ 2 (radial F) :=
  smooth.comp ((H.restrict_scalars ℝ).norm_sq ℝ)

public lemma first (H : ContDiff ℂ 2 F) (e p : P) :
    direction e (radial F) p = slope (‖F p‖^2) *
      (2 * Inner.inner ℝ (F p) (fderiv ℂ F p e)) := by
  have A := ((H.differentiable (by decide) p).hasFDerivAt.restrictScalars ℝ).norm_sq
  have B := ((slope_at _).comp_hasFDerivAt p A).fderiv
  change fderiv ℝ (profile ∘ fun x ↦ ‖F x‖ ^ 2) p e = _
  rw [B]
  simp [mul_add]

@[expose] public def expression (z a b : ℂ) :=
  4 * curvature (‖z‖^2) * (Inner.inner ℝ z a)^2 +
    2 * slope (‖z‖^2) * (Inner.inner ℝ z b + ‖a‖^2)

public lemma evaluate (H : ContDiff ℂ 2 F) (e p : P) :
    second e (radial F) p =
      expression (F p) (fderiv ℂ F p e) (fderiv ℂ (fderiv ℂ F) p e e) := by
  have A := (H.differentiable (by decide) p).hasFDerivAt.restrictScalars ℝ
  have U := (curvature_at _).comp_hasFDerivAt p A.norm_sq
  have D : Differentiable ℂ (fderiv ℂ F) :=
    (H.fderiv_right (m:=1) (by decide)).differentiable (by decide)
  have V := A.inner ℝ (((D p).hasFDerivAt.clm_apply (hasFDerivAt_const e p)).restrictScalars ℝ)
  have W := (U.mul (V.const_mul 2)).fderiv
  rw [second,show direction e (radial F) = _ from funext (first H e)]
  unfold direction
  erw [W]
  simp [expression,fderivInnerCLM_apply,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring
end Green
end Tube

end
end MandelbrotArea.Periods.Backward
