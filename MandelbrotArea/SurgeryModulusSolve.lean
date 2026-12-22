module

public import MandelbrotArea.SurgeryModulusVector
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

/-!
# The infinitesimal conjugacy equation on the whole filled Julia set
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

public lemma full (s : c ∈ M) (h : Family φ B) (p : x ∈ body c) :
    Summable (fun n : ℕ ↦ (HolomorphicTests.advance c)^[n] (φ n) x) :=
  (summable_nat_add_iff 1).mp (summable_vec s p h)

/-- Decomposition at every point in the filled Julia set. -/
public theorem equation (s : c ∈ M) (h : Family φ B) (p : x ∈ body c) :
    φ 1 (quad c x) + vector c (fun n ↦ φ (n+1)) (quad c x) =
      project c φ 1 + 2*x*vector c φ x := by
  have d := full s (h.change (fun n ↦ n+1)) (forward p)
  have o : c ∈ body c := contains s 0
  have b := full s (h.change (fun n ↦ n+1)) o
  have r : φ 1 (quad c x) + vector c (fun n ↦ φ (n+1)) (quad c x) =
      ∑' n : ℕ, (HolomorphicTests.advance c)^[n] (φ (n+1)) (quad c x) := by
    rw [d.tsum_eq_zero_add]; rfl
  have u : project c φ 1 = ∑' n : ℕ, (HolomorphicTests.advance c)^[n] (φ (n+1)) c := by
    unfold HolomorphicTests.project
    refine tsum_congr fun n ↦ ?_
    rw [add_comm 1]
    rfl
  rw [r,u,← sub_eq_iff_eq_add',← d.tsum_sub b,vector,← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [iterate_succ_apply',HolomorphicTests.advance]
  by_cases l : x=0
  · simp [quad,l]
  exact (mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero l) _).symm

public theorem stationary (s : c ∈ M) (h : DiffContOnCl ℂ f (ball 0 5)) (p : x ∈ body c) :
    f (quad c x) + vector c (fun _ ↦ f) (quad c x) =
      HolomorphicTests.scalar c f + 2*x*vector c (fun _ ↦ f) x := by
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:ℂ) 5).exists_bound_of_continuousOn h.continuousOn_ball
  exact equation s (φ:=fun _ ↦ f) (B:=B)
    ⟨fun _ ↦ h,fun _ z u ↦ b z (sphere_subset_closedBall u)⟩ p
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
