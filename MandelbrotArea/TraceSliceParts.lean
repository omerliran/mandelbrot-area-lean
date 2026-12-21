module

public import MandelbrotArea.TraceSliceLinear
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
# Integration by parts on each dynamical plane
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

public lemma once (H : ContDiff ℝ 2 φ) (e : ℂ) :
    ContDiff ℝ 1 (direction e φ) :=
  (H.fderiv_right (by decide : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const

public lemma twice (H : ContDiff ℝ 2 φ) (e : ℂ) :
    Continuous (second e φ) :=
  ((once H e).fderiv_right (by decide : (0:WithTop ℕ∞)+1 ≤ 1)).continuous.clm_apply
    continuous_const

public lemma continuous_lap (H : ContDiff ℝ 2 φ) : Continuous (lap φ) :=
  (twice H _).add (twice H _)

public lemma integrable_mul (f : Continuous φ) (g : Continuous ψ)
    (K : HasCompactSupport ψ) :
    Integrable (fun p ↦ φ p * ψ p) :=
  (f.mul g).integrable_of_hasCompactSupport (HasCompactSupport.mul_left K)

public theorem move_two (f : ContDiff ℝ 2 φ) (g : ContDiff ℝ 2 ψ)
    (K : HasCompactSupport ψ) (e : ℂ) :
    (∫ p, φ p * second e ψ p) = ∫ p, second e φ p * ψ p := by
  have A := (once f e).continuous
  have B := (once g e).continuous
  have L : HasCompactSupport (direction e ψ) := K.fderiv_apply ℝ e
  have C := integrable_mul A B L
  have U := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f:=φ) (g:=direction e ψ) (v:=e) C
    (integrable_mul f.continuous (twice g e) (L.fderiv_apply ℝ e))
    (integrable_mul f.continuous B L)
    (fun p _ ↦ f.differentiable (by decide) p)
    (fun p _ ↦ (once g e).differentiable (by decide) p)
  have V := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f:=direction e φ) (g:=ψ) (v:=e)
    (integrable_mul (twice f e) g.continuous K) C (integrable_mul A g.continuous K)
    (fun p _ ↦ (once f e).differentiable (by decide) p)
    (fun p _ ↦ g.differentiable (by decide) p)
  exact U.trans ((congrArg Neg.neg V).trans (neg_neg _))

public lemma compact_second (K : HasCompactSupport ψ) (e : ℂ) :
    HasCompactSupport (second e ψ) :=
  (K.fderiv_apply ℝ e).fderiv_apply ℝ e

public lemma compact_lap (K : HasCompactSupport ψ) :
    HasCompactSupport (lap ψ) :=
  (compact_second K _).add (compact_second K _)

public theorem move_lap (f : ContDiff ℝ 2 φ) (g : ContDiff ℝ 2 ψ)
    (K : HasCompactSupport ψ) :
    (∫ p, φ p * lap ψ p) = ∫ p, lap φ p * ψ p := by
  simp only [lap,mul_add,add_mul]
  rw [integral_add (integrable_mul f.continuous (twice g _) (compact_second K _))
    (integrable_mul f.continuous (twice g _) (compact_second K _)),
    integral_add (integrable_mul (twice f _) g.continuous K)
    (integrable_mul (twice f _) g.continuous K),move_two f g K,move_two f g K]
end Slice
end Tube

end
end MandelbrotArea.Periods.Backward
