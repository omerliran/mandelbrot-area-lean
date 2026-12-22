module

public import MandelbrotArea.SurgeryModulusIntegral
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
# Integrating differences of two pole transfers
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

/-- The change of an iterated divided difference has the difference of the two kernels. -/
public theorem transfer (s : c ∈ M) (p : x ∈ body c) (q : y ∈ body c)
    (h : DiffContOnCl ℂ f (ball 0 5)) (n : ℕ) (b : ℂ) :
    ((2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0,5),
      b * ((field c w n x - field c w n y) * f w)) =
      b * ((HolomorphicTests.advance c)^[n] f x - (HolomorphicTests.advance c)^[n] f y) := by
  simp_rw [sub_mul]
  rw [circleIntegral.integral_const_mul,circleIntegral.integral_sub
    (circle s p h n) (circle s q h n),← formula s p h,← formula s q h]
  simp only [smul_eq_mul]
  ring

public theorem family (s : c ∈ M) (p : x ∈ body c) (q : y ∈ body c)
    (h : Family φ B) (J : Finset ℕ) (b : ℕ → ℂ) :
    ((2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0,5),
      ∑ n ∈ J, b n * ((field c w n x - field c w n y) * φ n w)) =
      ∑ n ∈ J, b n * ((HolomorphicTests.advance c)^[n] (φ n) x - (HolomorphicTests.advance c)^[n] (φ n) y) := by
  have u (n) :
      CircleIntegrable (fun w ↦ b n * ((field c w n x - field c w n y) * φ n w)) 0 5 :=
    ContinuousOn.circleIntegrable (by norm_num) (continuousOn_const.mul
      (((cont s p n).sub (cont s q n)).mul
        ((h.analytic n).continuousOn_ball.mono sphere_subset_closedBall)))
  rw [circleIntegral.integral_fun_sum
    (f:=fun n w ↦ b n * ((field c w n x - field c w n y) * φ n w))
    (fun n _ ↦ u n),Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ transfer s p q (h.analytic n) n (b n)
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
