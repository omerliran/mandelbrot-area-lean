module

public import MandelbrotArea.SurgeryCauchyRational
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
# Opposite lifts give an exact recursion even through centers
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
variable {f g : ℂ → ℂ}
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

/-- Opposite preimages cancel when the moving pole is the critical point. -/
public lemma opposite (e : critical i c = 0) (n : ℕ) (w : ℂ) :
    charge c w (n+1) i = 0 := by
  rw [charge,node_sum]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  let u := Complex.sqrt (y-c)
  change (∑ x ∈ ({u,-u} : Finset ℂ), (mulAt c x (n+1))⁻¹^2 * (x-critical i c)⁻¹) = 0
  by_cases b : u = -u
  · have t : u = 0 := by linear_combination b/2
    simp [t,e]
  rw [Finset.sum_pair b,step_multiplier,step_multiplier,
    show quad c (-u) = quad c u by simp [quad],e,sub_zero,sub_zero,mul_neg,mul_neg,
    inv_neg,inv_neg,neg_sq]
  ring

/-- The recurrence now also holds through every center. -/
public lemma next_charge (s : c ∈ M) (a : 5 ≤ ‖w‖) (n i : ℕ) :
    charge c w (n+1) i = (2 * critical i c)⁻¹ *
      (charge c w n (i+1) - charge c w n 0) := by
  by_cases h : critical i c = 0
  · rw [opposite h,h,mul_zero,inv_zero,zero_mul]
  rw [ExteriorKernel.shifted s a,inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero h)]
end HolomorphicTests
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
