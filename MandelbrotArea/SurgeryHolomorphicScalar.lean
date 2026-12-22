module

public import MandelbrotArea.SurgeryHolomorphicUniversal
public import MandelbrotArea.SurgeryHolomorphicPrefix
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
# The common scalar and its finite-time error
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
open ExteriorKernel
namespace HolomorphicTests
variable {f g : ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- A single functional determined by divided differences at the critical value. -/
@[expose] public def scalar (c : ℂ) (f : ℂ → ℂ) := ∑' n, row c f n 0

public theorem prefix_scalar (s : InfiniteReturns c) (h : DiffContOnCl ℂ f (ball 0 5))
    (u : ∀ z ∈ sphere (0:ℂ) 5, ‖f z‖ ≤ B) (n : ℕ) :
    ‖(∑ i ∈ Finset.range (n+1), (dyn c i)⁻¹ * f (critical i c)) -
      (∑ i ∈ Finset.range (n+1), (dyn c i)⁻¹) * scalar c f‖ ≤
      35840 * B * ‖dyn c n‖⁻¹ := by
  have k : Family (fun _ ↦ f) B := ⟨fun _ ↦ h,fun _ ↦ u⟩
  have j : ∀ i, project c (fun _ ↦ f) i = scalar c f := fun _ ↦ rfl
  have b := telescope s k n
  simp_rw [j,mul_sub] at b
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at b
  rw [b,norm_mul,norm_neg,norm_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (tail_bound s.exceptional_mem.1 k n) (by positivity)

public theorem rigidity {L : Dual} (s : c ∈ M)
    (h : DiffContOnCl ℂ f (ball 0 5)) (v : Invariant c δ L) :
    L (fun i ↦ f (critical i c)) = scalar c f := by
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:ℂ) 5).exists_bound_of_continuousOn h.continuousOn_ball
  have k : Family (fun _ ↦ f) B := ⟨fun _ ↦ h,fun _ z u ↦ b z (sphere_subset_closedBall u)⟩
  have j : project c (fun _ ↦ f) = scalar c f • (1:ℕ → ℂ) :=
    funext fun i ↦ by rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]; rfl
  rw [value s k v,j,map_smul,v.one,smul_eq_mul,mul_one]
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
