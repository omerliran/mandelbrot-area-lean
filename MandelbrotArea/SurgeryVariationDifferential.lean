module

public import MandelbrotArea.SurgeryVariationHolomorphic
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
# The infinitesimal derivative identity including critical points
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

/-- Phase correction for a single test function. Its negative is the
phase velocity at constant multiplier. -/
@[expose] public def phaseField (c : ℂ) (f : ℂ → ℂ) := vector c (fun _ ↦ f)

public lemma regular_phase (s : c ∈ M) (h : DiffContOnCl ℂ f (ball 0 5)) :
    AnalyticOnNhd ℂ (phaseField c f) (interior (body c)) := by
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:ℂ) 5).exists_bound_of_continuousOn h.continuousOn_ball
  exact analytic_vector s (φ:=fun _ ↦ f) (B:=B)
    ⟨fun _ ↦ h,fun _ z u ↦ b z (sphere_subset_closedBall u)⟩

public theorem differentiated (s : c ∈ M) (h : DiffContOnCl ℂ f (ball 0 5))
    (p : x ∈ interior (body c)) :
    deriv f (quad c x)*(2*x) - 2*phaseField c f x =
      (deriv (phaseField c f) x - deriv (phaseField c f) (quad c x)) * (2*x) := by
  have a := regular_phase s h
  have t : quad c x ∈ interior (body c) := Julia.interior_forward p 1
  have v : quad c x ∈ ball (0:ℂ) 5 := mem_ball_zero_iff.mpr
    ((show ‖quad c x‖ ≤ 2 from (forward (interior_subset p)) 0).trans_lt (by norm_num))
  have e : (f ∘ quad c + phaseField c f ∘ quad c) =ᶠ[𝓝 x]
      (fun z ↦ HolomorphicTests.scalar c f + 2*z*phaseField c f z) :=
    Eventually.mono (isOpen_interior.eventually_mem p)
      (fun _ j ↦ stationary s h (interior_subset j))
  have d := (h.differentiableOn.differentiableAt (isOpen_ball.mem_nhds v)).hasDerivAt
  have y := (a _ t).differentiableAt.hasDerivAt
  have b := (d.comp x (quad_deriv c x)).add (y.comp x (quad_deriv c x))
  have k := (((hasDerivAt_id' x).const_mul (2:ℂ)).fun_mul
    (a _ p).differentiableAt.hasDerivAt).const_add (HolomorphicTests.scalar c f)
  have l := b.unique (k.congr_of_eventuallyEq e)
  linear_combination l
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
