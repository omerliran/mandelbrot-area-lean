module

public import MandelbrotArea.TraceDirectionalWeighted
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
# A common limiting family and the polarization weights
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

public abbrev Family := ∀ e : P, ‖e‖ ≤ 1 → Space

/-- All directions are taken along one and the same limiting filter. -/
public structure System (μ : Space) (V : Family) : Prop where
  trace : Limit μ
  repr : ∀ e (u : ‖e‖ ≤ 1), Represents μ e (V e u)
  joint : ∃ L : Filter ℕ, L.NeBot ∧ L ≤ atTop ∧ Tendsto model L (𝓝 μ) ∧
    ∀ e (u : ‖e‖ ≤ 1), Tendsto (component u) L (𝓝 (V e u))

public theorem assemble (H : Limit μ) : ∃ V, System μ V := by
  obtain ⟨L,l,v,t⟩ := H.cluster
  have h := Ultrafilter.of_le L
  have k (e : P) (u : ‖e‖ ≤ 1) := represents (h.trans v) (t.mono_left h) u
  choose V a b using k
  exact ⟨V,H,a,Ultrafilter.of L,inferInstance,h.trans v,t.mono_left h,b⟩

/-- Polarization with twice the real and imaginary parts of the
off-diagonal entry. The common factor of two is kept in the weights. -/
@[expose] public def mix (a b e d : P) (ψ : P → ℝ) (p : P) :=
  pair a ψ p + pair b ψ p - (pair e ψ p + pair d ψ p)

public lemma mix_cont (g : ContDiff ℝ 2 ψ) (a b e d : P) :
    Continuous (mix a b e d ψ) :=
  ((continuous_pair g _).add (continuous_pair g _)).sub
    ((continuous_pair g _).add (continuous_pair g _))

public lemma mix_compact (K : HasCompactSupport ψ) (a b e d : P) :
    HasCompactSupport (mix a b e d ψ) :=
  ((compact_pair K _).add (compact_pair K _)).sub
    ((compact_pair K _).add (compact_pair K _))

@[expose] public def term (τ : Space) (ψ : P → ℝ) (n : ℕ) :=
  ∫ p in zone, Weak.error n p * ψ p ∂(τ : Measure P)

variable {V : Family}

public theorem mix_integrable (H : System μ V) (u : ‖e‖ ≤ 1)
    (g : ContDiff ℝ 2 ψ) (K : HasCompactSupport ψ) (a b k d : P) (n : ℕ) :
    IntegrableOn (fun p ↦ Weak.error n p * mix a b k d ψ p) zone
      (V e u : Measure P) :=
  weighted_integrable H.trace (H.repr e u).dominated
    (mix_cont g ..) (mix_compact K ..) n

public theorem mix_limit (H : System μ V) (u : ‖e‖ ≤ 1)
    (g : ContDiff ℝ 2 ψ) (K : HasCompactSupport ψ) (a b k d : P) :
    Tendsto (term (V e u) (mix a b k d ψ)) atTop (𝓝 0) :=
  weighted H.trace (H.repr e u).dominated (mix_cont g ..) (mix_compact K ..)
end Directional
end Tube

end
end MandelbrotArea.Periods.Backward
