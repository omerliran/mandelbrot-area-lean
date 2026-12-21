module

public import MandelbrotArea.TraceSliceDirection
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
# Localized linearity of the planar Laplacian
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

public lemma same (A : φ =ᶠ[𝓝 p] ψ) : lap φ p = lap ψ p := by
  have B (v : ℂ) : direction v φ =ᶠ[𝓝 p] direction v ψ :=
    A.eventuallyEq_nhds.mono fun x hx ↦ by rw [direction,direction,hx.fderiv_eq]
  simp only [lap,second,direction,(B _).fderiv_eq]

public lemma localized (H : ContDiffAt ℝ 2 φ p) (e : ℂ) :
    DifferentiableAt ℝ (direction e φ) p :=
  ((H.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt (by decide)

public theorem lap_sum (H : ContDiffAt ℝ 2 φ p) (K : ContDiffAt ℝ 2 ψ p) :
    lap (fun x ↦ φ x + b * ψ x) p = lap φ p + b * lap ψ p := by
  have aux {U V : ℂ → ℝ} {y : ℂ} (A : DifferentiableAt ℝ U y)
      (B : DifferentiableAt ℝ V y) (e : ℂ) :
      direction e (fun x ↦ U x + b * V x) y =
        direction e U y + b * direction e V y := by
    unfold direction
    rw [fderiv_fun_add A (B.const_mul b),fderiv_const_mul B]
    rfl
  have step (e : ℂ) :
      second e (fun x ↦ φ x + b * ψ x) p = second e φ p + b * second e ψ p := by
    have A : direction e (fun x ↦ φ x + b * ψ x) =ᶠ[𝓝 p]
        fun y ↦ direction e φ y + b * direction e ψ y := by
      filter_upwards [H.eventually (by decide),K.eventually (by decide)] with y hy ky
      exact aux (hy.differentiableAt (by decide)) (ky.differentiableAt (by decide)) e
    rw [second,direction,A.fderiv_eq]
    exact aux (localized H e) (localized K e) e
  rw [lap,step,step,lap,lap]
  ring

public theorem lap_const (b : ℝ) (p : ℂ) : lap (fun _ ↦ b) p = 0 := by
  have U (e : ℂ) : direction e (fun _ ↦ b) = fun _ ↦ 0 := by
    funext x
    simp [direction]
  rw [lap,second,second,U,U]
  simp [direction]
end Slice
end Tube

end
end MandelbrotArea.Periods.Backward
