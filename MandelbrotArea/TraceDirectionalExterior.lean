module

public import MandelbrotArea.TraceDirectionalCutoff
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
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The entire exterior term including the transition of the cutoff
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

@[expose] public def logOutside (n : ℕ) : P → ℝ :=
  {p : P | p.1 ∉ M}.indicator (Weak.error n)

public lemma restrict_slice (τ : Space) (n : ℕ)
    (K : tsupport ψ ⊆ closedBall (0:P) (11/4)) (a b k d : P) :
    slice τ (logOutside n) (mix a b k d ψ) = term τ (mix a b k d ψ) n := by
  rw [term,← integral_indicator zone_open.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun p ↦ ?_
  by_cases v : ‖p.1‖ < 3
  · have e : p ∈ zone ↔ p.1 ∉ M :=
      ⟨fun h ↦ h.2,fun h ↦ ⟨mem_ball_zero_iff.mpr v,h⟩⟩
    by_cases u : p.1 ∈ M <;> simp [logOutside,e,u]
  have Z : p ∉ zone := fun h ↦ v (mem_ball_zero_iff.mp h.1)
  simp [Z,logOutside,test_vanish ψ K a b k d (not_lt.mp v)]

public theorem exterior (H : System μ V) (g : ContDiff ℝ 2 ψ)
    (K : tsupport ψ ⊆ closedBall (0:P) (11/4)) :
    Tendsto (fun n ↦ action V (logOutside n) ψ) atTop (𝓝 0) := by
  have B : HasCompactSupport ψ :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) K
  unfold action
  simp_rw [restrict_slice _ _ K]
  exact exteriorTerm_zero H g B

/-- The same cutoff works in every degree. -/
public theorem cutoff_exterior (H : System μ V) :
    Tendsto (fun n ↦ action V (logOutside n) test) atTop (𝓝 0) :=
  exterior H test_smooth test_support
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
