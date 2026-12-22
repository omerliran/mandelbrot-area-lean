module

public import MandelbrotArea.SurgeryDeformCurve
public import MandelbrotArea.SurgeryDeformTrajectory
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Realization of the exact velocities by analytic parameter and phase curves
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response


variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding

open Obstruction MandelbrotArea.Univalent
open Renorm.Julia
open ExteriorKernel
open HolomorphicTests
namespace KernelModulus
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

variable {a₀ x₀ y₀ u v y₁ z₁ : ℂ} {α₀ β₀ : ℂ → ℂ}
  {D : ℂ × ℂ × ℂ → ℂ × ℂ}
/-- The unique linearized solution is realized by analytic curves of
actual parameters and periodic points with exactly constant multiplier. -/
public theorem deformation (h : DiffContOnCl ℂ f (ball 0 5))
    (a : Attracts c x (n+1)) (e : ExactMark c x (n+1)) :
    ∃ α β : ℂ → ℂ, AnalyticAt ℂ α 0 ∧ AnalyticAt ℂ β 0 ∧ α 0 = c ∧ β 0 = x ∧
      deriv α 0 = -HolomorphicTests.scalar c f ∧ deriv β 0 = -phaseField c f x ∧
      ∀ᶠ t in 𝓝 (0:ℂ), (changeMap c f t (α t))^[n+1] (β t) = β t ∧
        HasDerivAt ((changeMap c f t (α t))^[n+1]) (mulAt c x (n+1)) (β t) := by
  obtain ⟨α,β,d,r,p,q,v,u⟩ := curve h a e
  have i := d.differentiableAt.hasDerivAt
  have j := r.differentiableAt.hasDerivAt
  obtain ⟨l,k⟩ := trajectory h (interior_subset (Surgery.Hybrid.basin a)) p q i j (n+1)
  have g : driven c x f (deriv α 0) (deriv β 0) (n+1) = (deriv β 0,0) := by
    apply Prod.ext
    · exact (l.congr_of_eventuallyEq (show β =ᶠ[𝓝 (0:ℂ)]
        fun t ↦ (packet c f t (α t) (β t) (n+1)).1 from
        v.mono fun _ t ↦ (congrArg Prod.fst t).symm)).unique j
    exact (k.congr_of_eventuallyEq (show (fun _ ↦ mulAt c x (n+1)) =ᶠ[𝓝 (0:ℂ)]
      fun t ↦ (packet c f t (α t) (β t) (n+1)).2 from
      v.mono fun _ t ↦ by simp only [t])).unique (hasDerivAt_const _ _)
  obtain ⟨s,t⟩ := (velocity a e h _ _).mp g
  refine ⟨α,β,d,r,p,q,s,t,?_⟩
  filter_upwards [v,u] with t z o
  rw [← phase_packet,z]
  exact ⟨rfl,o⟩
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
