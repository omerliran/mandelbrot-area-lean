module

public import MandelbrotArea.SurgeryCauchyField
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
# The exact Cauchy recurrence from the two inverse lifts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w v u₀ : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


open Spectrum
open Obstruction.Sliding
open Renorm.Envelope Renorm.Expansion Renorm.Julia Surgery.RootFloor
open Obstruction MandelbrotArea.Univalent
namespace ExteriorKernel
variable {α : ℝ} {G : ℕ → ℂ}
open scoped ComplexConjugate

public lemma omitted (s : c ∈ M) (a : 5 ≤ ‖w‖) (e : x ∈ nodes c w n) (i : ℕ) :
    critical i c ≠ x := by
  intro h
  have t := away s a e i
  rw [h,dist_self] at t
  linarith only [t,(node_disk s a e).1]

public lemma shifted (s : c ∈ M) (a : 5 ≤ ‖w‖) (n : ℕ) :
    charge c w n (i+1) - charge c w n 0 = 2 * critical i c * charge c w (n+1) i := by
  have q : critical (i+1) c = quad c (critical i c) := by
    rw [critical_eq,critical_eq,iterate_succ_apply']
  have o : critical 0 c = c := critical_eq 0 c
  rw [charge,charge,charge,node_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y e
  by_cases h : critical i c = 0
  · simp [q,h,quad,show critical 0 c = c from o]
  have b : y ≠ c := by rw [← o]; exact (omitted s a e 0).symm
  have d : quad c (critical i c) ≠ y := q ▸ omitted s a e (i+1)
  have l := lift_kernel b d h
  have r : ∀ x ∈ lifts c y, (mulAt c x (n+1))⁻¹^2 =
      (mulAt c y n)⁻¹^2 * (4*(y-c))⁻¹ := by
    intro x v
    have z : y-c = x^2 := by rw [← lifted.mp v,quad,add_sub_cancel_right]
    rw [step_multiplier,lifted.mp v,z,inv_pow,inv_pow,← mul_inv]
    congr 1
    ring
  have k : (∑ x ∈ lifts c y, (mulAt c x (n+1))⁻¹^2 * (x-critical i c)⁻¹) =
      -((mulAt c y n)⁻¹^2 * ((4*(y-c))⁻¹ * ∑ x ∈ lifts c y, (critical i c-x)⁻¹)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x m ↦ ?_
    rw [r x m,← neg_sub (critical i c),inv_neg]
    ring
  rw [k,l,q,o,← neg_sub (quad c (critical i c)),← neg_sub c y,inv_neg,inv_neg]
  field_simp
  ring
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
