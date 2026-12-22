module

public import MandelbrotArea.SurgeryResponseZero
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
# Holomorphic parameter dependence across critical returns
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
/-- It is enough to know holomorphic dependence of the original test
values on the critical orbit. This works across all the centers in U. -/
public theorem row_analytic (o : IsOpen U) (l : U ⊆ M) (h : ∀ z ∈ U, Family (P z) B)
    (d : ∀ j i, AnalyticOnNhd ℂ (fun z ↦ P z j (critical i z)) U) (j n i : ℕ) :
    AnalyticOnNhd ℂ (fun z ↦ HolomorphicTests.row z (P z j) n i) U := by
  induction n generalizing i with
  | zero => exact d j i
  | succ n ih =>
    have y : ∀ c ∈ U, critical i c ≠ 0 →
        AnalyticAt ℂ (fun z ↦ HolomorphicTests.row z (P z j) (n+1) i) c := by
      intro c b t
      simp only [HolomorphicTests.row_succ]
      exact ((analyticAt_const.mul ((critical_entire i).analyticAt c)).inv
        (mul_ne_zero two_ne_zero t)).mul ((ih (i+1) c b).sub (ih 0 c b))
    intro c b
    by_cases e : critical i c = 0
    · rcases ((critical_entire i).analyticAt c).eventually_eq_zero_or_eventually_ne_zero with a|a
      · apply (analyticAt_const (v:=(0:ℂ))).congr
        filter_upwards [a] with z hz
        simp [HolomorphicTests.row_succ,hz]
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
        (regular_zero o l b h e j n)
      filter_upwards [a,mem_nhdsWithin_of_mem_nhds (o.mem_nhds b)] with z hz t
      exact (y z t hz).differentiableAt
    exact y c b e
end TestResponse
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
