module

public import MandelbrotArea.SurgeryModulusBody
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
# Inverse transfer identity for every pole in the filled Julia set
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

public lemma center (c w : ℂ) (n : ℕ) : field c w (n+1) 0 = 0 := by
  rw [field,node_sum]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  let u := Complex.sqrt (y-c)
  change (∑ x ∈ ({u,-u} : Finset ℂ), (mulAt c x (n+1))⁻¹^2 * (x-0)⁻¹) = 0
  by_cases b : u = -u
  · have t : u = 0 := by linear_combination b/2
    simp [t]
  rw [Finset.sum_pair b,step_multiplier,step_multiplier,
    show quad c (-u) = quad c u by simp [quad],sub_zero,sub_zero,mul_neg,mul_neg,
    inv_neg,inv_neg,neg_sq]
  ring

public lemma recurrence (s : c ∈ M) (a : 5 ≤ ‖w‖) (p : z ∈ body c) (n : ℕ) :
    field c w n (quad c z) - field c w n c = 2*z*field c w (n+1) z := by
  rw [field,field,field,node_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y e
  by_cases h : z = 0
  · simp [h,quad]
  have b : y ≠ c := different s a (contains s 0) e
  have d : quad c z ≠ y := (different s a (forward p) e).symm
  have l := lift_kernel b d h
  have r : ∀ x ∈ lifts c y, (mulAt c x (n+1))⁻¹^2 =
      (mulAt c y n)⁻¹^2 * (4*(y-c))⁻¹ := by
    intro x v
    have z : y-c = x^2 := by rw [← lifted.mp v,quad,add_sub_cancel_right]
    rw [step_multiplier,lifted.mp v,z,inv_pow,inv_pow,← mul_inv]
    congr 1
    ring
  have k : (∑ x ∈ lifts c y, (mulAt c x (n+1))⁻¹^2 * (x-z)⁻¹) =
      -((mulAt c y n)⁻¹^2 * ((4*(y-c))⁻¹ * ∑ x ∈ lifts c y, (z-x)⁻¹)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x m ↦ ?_
    rw [r x m,← neg_sub z,inv_neg]
    ring
  rw [k,l,← neg_sub (quad c z),← neg_sub c y,inv_neg,inv_neg]
  field_simp
  ring

public lemma next_field (s : c ∈ M) (a : 5 ≤ ‖w‖) (p : z ∈ body c) (n : ℕ) :
    field c w (n+1) z = (2*z)⁻¹ * (field c w n (quad c z) - field c w n c) := by
  by_cases h : z = 0
  · rw [h,center,mul_zero,inv_zero,zero_mul]
  rw [recurrence s a p,inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero h)]
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
