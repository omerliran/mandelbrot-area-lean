module

public import MandelbrotArea.SurgeryDeformAnalytic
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
# Velocity of the phase map and of its spatial derivative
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
public lemma small_term {y : ℂ → ℂ} (d : DifferentiableAt ℂ y 0) :
    HasDerivAt (fun t : ℂ ↦ t * y t) (y 0) 0 := by
  simpa using (hasDerivAt_id' (0:ℂ)).fun_mul d.hasDerivAt

public lemma input (h : DiffContOnCl ℂ f (ball 0 5)) (b : quad c x ∈ ball (0:ℂ) 5)
    (j : β₀ 0 = x)
    (a : HasDerivAt α₀ u 0) (d : HasDerivAt β₀ v 0) :
    HasDerivAt (fun t ↦ changeMap c f t (α₀ t) (β₀ t)) (2*x*v+u+f (quad c x)) 0 ∧
    HasDerivAt (fun t ↦ 2*β₀ t + t*(deriv f (quad c (β₀ t))*(2*β₀ t)))
      (2*v+deriv f (quad c x)*(2*x)) 0 := by
  have l : AnalyticAt ℂ f (quad c (β₀ 0)) := by
    rw [j]; exact h.differentiableOn.analyticOnNhd isOpen_ball _ b
  have y := ((quad_deriv c _).comp 0 d).differentiableAt
  have w := small_term (l.differentiableAt.comp 0 y)
  have g := small_term ((l.deriv.differentiableAt.comp 0 y).fun_mul
    (d.const_mul 2).differentiableAt)
  simp only [comp_apply,j] at w g
  have t := (d.fun_pow 2).fun_add a
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,j] at t
  exact ⟨t.fun_add w,(d.const_mul 2).fun_add g⟩
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
