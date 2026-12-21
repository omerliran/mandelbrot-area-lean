module

public import MandelbrotArea.TraceDirectionalSystem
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
# The exterior term of the polarized Hessian pairing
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

variable {V : Family}

/-- The exterior part of the signed pairing in the four
directions. The convention is D = (i/π) ∂∂̄. -/
@[expose] public def exteriorTerm (V : Family) (ψ : P → ℝ) (n : ℕ) :=
  (term (V coord unit_coord) (mix diag twist coord coord ψ) n +
    term (V fiber unit_fiber) (mix diag twist fiber fiber ψ) n -
    (term (V diag unit_diag) (mix diag 0 coord fiber ψ) n +
     term (V twist unit_twist) (mix twist 0 coord fiber ψ) n)) / π^2

public theorem exteriorTerm_zero (H : System μ V)
    (g : ContDiff ℝ 2 ψ) (K : HasCompactSupport ψ) :
    Tendsto (exteriorTerm V ψ) atTop (𝓝 0) := by
  have T := (((mix_limit H unit_coord g K diag twist coord coord).add
    (mix_limit H unit_fiber g K diag twist fiber fiber)).sub
    ((mix_limit H unit_diag g K diag 0 coord fiber).add
      (mix_limit H unit_twist g K twist 0 coord fiber))).div_const (π^2)
  rw [zero_add,sub_self,zero_div] at T
  exact T

public lemma null_pair (ψ : P → ℝ) (p : P) : pair 0 ψ p = 0 := by
  simp [pair,second,direction]

@[expose] public def realPart (φ : P → ℝ) (p : P) :=
  mix diag 0 coord fiber φ p / 2

@[expose] public def imagPart (φ : P → ℝ) (p : P) :=
  mix twist 0 coord fiber φ p / 2

/-- Polarized determinant of the complex Hessians, using four times
the standard Levi entries in each argument. -/
@[expose] public def wedge (φ ψ : P → ℝ) (p : P) :=
  (pair coord φ p * pair fiber ψ p + pair fiber φ p * pair coord ψ p -
    2 * (realPart φ p * realPart ψ p + imagPart φ p * imagPart ψ p)) / (4*π^2)

public theorem polarized (φ ψ : P → ℝ) (p : P) :
    wedge φ ψ p =
      ((pair coord φ p / 8) * mix diag twist coord coord ψ p +
       (pair fiber φ p / 8) * mix diag twist fiber fiber ψ p -
       ((pair diag φ p / 8) * mix diag 0 coord fiber ψ p +
        (pair twist φ p / 8) * mix twist 0 coord fiber ψ p)) / π^2 := by
  simp only [wedge,realPart,imagPart,mix,null_pair]
  ring
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
