module

public import MandelbrotArea.TraceGreenPair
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
# Four-dimensional Laplacian of finite pullback potentials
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

variable {φ ψ : P → ℝ} {e a p : P}

public lemma once (H : ContDiff ℝ 2 φ) (e : P) :
    ContDiff ℝ 1 (direction e φ) :=
  (H.fderiv_right (by decide : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiff_const

public lemma twice (H : ContDiff ℝ 2 φ) (e : P) :
    Continuous (second e φ) :=
  ((once H e).fderiv_right (by decide : (0:WithTop ℕ∞)+1 ≤ 1)).continuous.clm_apply
    continuous_const

public lemma continuous_lap (H : ContDiff ℝ 2 φ) : Continuous (lap φ) :=
  ((twice H _).add (twice H _)).add ((twice H _).add (twice H _))

public lemma scalar (H : ContDiff ℝ 2 φ) (e p : P) (b : ℝ) :
    second e (fun x ↦ b * φ x) p = b * second e φ p := by
  have A : direction e (fun x ↦ b * φ x) = fun x ↦ b * direction e φ x := by
    funext x
    rw [direction,fderiv_const_mul (H.differentiable (by decide) x),smul_apply]
    rfl
  rw [second,A,direction,fderiv_const_mul ((once H e).differentiable (by decide) p),smul_apply]
  rfl

@[expose] public def approxGreen (n : ℕ) (p : P) :=
  ((2:ℝ)^n)⁻¹ * radial (poly n) p

public lemma smooth_approx (n : ℕ) : ContDiff ℝ 2 (approxGreen n) :=
  contDiff_const.mul (regular (polynomial n))

/-- Both derivative contributions enter with the same positive sign.
The full Laplacian is taken in the four real variables. -/
public theorem laplacian (n : ℕ) (p : P) :
    lap (approxGreen n) p = 4 * density n p := by
  have A (e : P) :
      pair e (approxGreen n) p = ((2:ℝ)^n)⁻¹ * pair e (radial (poly n)) p := by
    unfold pair approxGreen
    rw [scalar (regular (polynomial n)),scalar (regular (polynomial n)),mul_add]
  rw [lap,A,A,pair_radial (polynomial _),pair_radial (polynomial _),left,right,density,poly]
  ring
end Green
end Tube

end
end MandelbrotArea.Periods.Backward
