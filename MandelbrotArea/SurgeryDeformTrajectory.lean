module

public import MandelbrotArea.SurgeryDeformInput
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
# Differentiating the perturbed orbit at zero time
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
/-- The linearized equations apply to actual perturbed orbits. -/
public theorem trajectory (h : DiffContOnCl ℂ f (ball 0 5)) (b : x ∈ body c)
    (e : α₀ 0 = c) (j : β₀ 0 = x)
    (a : HasDerivAt α₀ u 0) (d : HasDerivAt β₀ v 0) (n : ℕ) :
    HasDerivAt (fun t ↦ (packet c f t (α₀ t) (β₀ t) n).1) (driven c x f u v n).1 0 ∧
    HasDerivAt (fun t ↦ (packet c f t (α₀ t) (β₀ t) n).2) (driven c x f u v n).2 0 := by
  induction n with
  | zero => exact ⟨d,hasDerivAt_const _ _⟩
  | succ n ih =>
    have t : quad c (point c x n) ∈ ball (0:ℂ) 5 := by
      rw [← point_step,mem_ball_zero_iff]
      exact (b (n+1)).trans_lt (by norm_num)
    obtain ⟨k,l⟩ := input h t (by rw [e,j,origin_phase]) a ih.1
    have w := l.fun_mul ih.2
    rw [e,j,origin_phase,origin_weight,zero_mul,add_zero] at w
    rw [driven,point_step]
    exact ⟨k,w⟩
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
