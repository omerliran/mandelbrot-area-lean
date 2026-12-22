module

public import MandelbrotArea.SurgeryResponseCauchy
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

import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic quartic velocity on the full interior of the Mandelbrot set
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
open KernelModulus
namespace TestResponse
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

variable {P : ℂ → ℕ → ℂ → ℂ} {T : ℂ → ℂ → ℂ} {Y : ℕ → ℂ → ℂ}
  {ι : Type} {Z : ι → ℂ → ℂ}
@[expose] public def quarticTest (c : ℂ) (_ : ℕ) (z : ℂ) := (z-c)^2

public lemma tests : Tests quarticTest 49 (interior M) := by
  refine ⟨isOpen_interior,interior_subset,?_,?_⟩
  · intro c u
    have b : c ∈ body c := contains (interior_subset u) 0
    refine ⟨fun n ↦ (show Differentiable ℂ (quarticTest c n) by unfold quarticTest; fun_prop).diffContOnCl,
      fun _ z v ↦ ?_⟩
    unfold quarticTest
    rw [norm_pow]
    have t : ‖z-c‖ ≤ 7 := (norm_sub_le _ _).trans
      (by rw [mem_sphere_zero_iff_norm.mp v]; linarith [show ‖c‖ ≤ 2 from b 0])
    exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans_eq (by norm_num)
  intro _ i c _
  exact (((critical_entire i).analyticAt c).sub analyticAt_id).pow 2

public theorem velocity_formula :
    quarticVelocity = fun c ↦ -series quarticTest 0 c := rfl

/-- The velocity extends holomorphically to all of the interior, even
without a density or hyperbolicity assumption. -/
public theorem holomorphic : AnalyticOnNhd ℂ quarticVelocity (interior M) := by
  rw [velocity_formula]
  exact fun z v ↦ (tests.holomorphic 0 z v).neg

public theorem derivative_series (h : c ∈ interior M) :
    HasSum (fun n ↦ -deriv (term quarticTest 0 n) c) (deriv quarticVelocity c) := by
  rw [velocity_formula]
  change HasSum _ (deriv (-series quarticTest 0) c)
  rw [((tests.holomorphic 0 c h).differentiableAt.hasDerivAt.neg).deriv]
  exact (tests.differentiate 0 h).neg

public theorem derivative_total (p : 0 < R) (m : closedBall c R ⊆ interior M) :
    ∑' n, ‖deriv (term quarticTest 0 n) c‖ ≤ 1756160 / R := by
  simpa only [show (35840:ℝ)*49=1756160 by norm_num] using tests.total 0 p m
end TestResponse
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
