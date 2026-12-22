module

public import MandelbrotArea.SurgeryModulusAnnulus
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
# A logarithmic loss after summing the distance scales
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

variable {ι : Type*} {I : Finset ι} {X : ι → ℂ} {D : ι → ℝ}

public theorem dyadic (e : 0 < δ)
    (p : ∀ i ∈ I, 0 < D i) (b : ∀ i ∈ I, D i ≤ dist z (X i))
    (h : ∀ i ∈ I, dist z (X i) ≤ 2^m * δ)
    (d : (I : Set ι).PairwiseDisjoint fun i ↦ ball (X i) (D i)) :
    ∑ i ∈ I, (D i)^2 * price δ (dist z (X i)) ≤ 16*((m:ℝ)+1)*δ := by
  classical
  induction m generalizing I with
  | zero =>
    simp only [pow_zero,one_mul] at h
    rw [Nat.cast_zero,zero_add,mul_one]
    refine le_trans ?_ (ExteriorKernel.polar e.le p b h d)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (min_le_left ..) (sq_nonneg _)
  | succ m ih =>
    let J := I.filter (fun i ↦ dist z (X i) ≤ 2^m * δ)
    have q : J ⊆ I := Finset.filter_subset _ _
    have l := ih (I:=J) (fun i r ↦ p i (q r)) (fun i r ↦ b i (q r))
      (fun i r ↦ (Finset.mem_filter.mp r).2) (fun _ i _ j t ↦ d (q i) (q j) t)
    have g : I \ J ⊆ I := Finset.sdiff_subset
    have r (i) (k : i ∈ I \ J) : 2^m * δ < dist z (X i) :=
      lt_of_not_ge fun t ↦ (Finset.mem_sdiff.mp k).2 (Finset.mem_filter.mpr ⟨g k,t⟩)
    have u (i) (k : i ∈ I \ J) : dist z (X i) ≤ 2*(2^m * δ) := by
      rw [← mul_assoc,← pow_succ']
      exact h i (g k)
    have o := annulus e (by positivity) (fun i k ↦ p i (g k)) (fun i k ↦ b i (g k))
      u r (fun _ i _ j t ↦ d (g i) (g j) t)
    rw [← Finset.sum_sdiff q,Nat.cast_succ]
    linarith only [o,l]
end KernelModulus
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
