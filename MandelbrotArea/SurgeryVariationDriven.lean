module

public import MandelbrotArea.SurgeryVariationDifferential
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
# Exact phase and multiplier velocities for a holomorphic test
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

/-- Driven phase and multiplier variations. The perturbation at z is
u + f(quad c z), and v is the initial phase velocity. -/
@[expose] public def driven (c x : ℂ) (f : ℂ → ℂ) (u v : ℂ) : ℕ → ℂ × ℂ
  | 0 => (v,0)
  | i+1 => let b := driven c x f u v i
           (2*point c x i*b.1+u+f (point c x (i+1)),
            (2*b.1+deriv f (point c x (i+1))*(2*point c x i))*mulAt c x i +
              2*point c x i*b.2)

public theorem solution (s : c ∈ M) (h : DiffContOnCl ℂ f (ball 0 5))
    (l : x ∈ interior (body c)) (n : ℕ) :
    driven c x f (-HolomorphicTests.scalar c f) (-phaseField c f x) n =
      (-phaseField c f (point c x n),
      (deriv (phaseField c f) x-deriv (phaseField c f) (point c x n))*mulAt c x n) := by
  induction n with
  | zero => simp [driven,point]
  | succ n ih =>
    have y := Julia.interior_forward l n
    have e := differentiated s h y
    have j : f (quad c (point c x n)) + phaseField c f (quad c (point c x n)) =
        HolomorphicTests.scalar c f + 2*point c x n*phaseField c f (point c x n) :=
      stationary s h (interior_subset y)
    rw [driven,ih,point_step,mulAt_step]
    dsimp only
    apply Prod.ext
    · dsimp only
      linear_combination j
    · dsimp only
      linear_combination mulAt c x n * e
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
