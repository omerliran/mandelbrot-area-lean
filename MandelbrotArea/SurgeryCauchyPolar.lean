module

public import MandelbrotArea.SurgeryCauchyMeasure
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
# An absolute Cauchy estimate independent of the number of scales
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

variable {ι : Type*} {I : Finset ι} {X : ι → ℂ} {D : ι → ℝ}

/-- Integrate the absolute value of a Cauchy kernel against the disk areas.
The constant does not depend on the number of scales. -/
public theorem polar (a : 0 ≤ R) (p : ∀ i ∈ I, 0 < D i)
    (b : ∀ i ∈ I, D i ≤ dist z (X i)) (h : ∀ i ∈ I, dist z (X i) ≤ R)
    (d : (I : Set ι).PairwiseDisjoint fun i ↦ ball (X i) (D i)) :
    ∑ i ∈ I, (D i)^2 / dist z (X i) ≤ 16*R := by
  classical
  induction I using Finset.strongInductionOn generalizing R with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with e|e
    · rw [e,Finset.sum_empty]; positivity
    obtain ⟨k,u,j⟩ := I.exists_max_image (fun i ↦ dist z (X i)) e
    let r := dist z (X k)
    have f : 0 < r := (p k u).trans_le (b k u)
    let J := I.filter (fun i ↦ dist z (X i) ≤ r/2)
    have q : J ⊂ I := by
      refine ⟨Finset.filter_subset _ _,fun t ↦ ?_⟩
      have m : r ≤ r/2 := (Finset.mem_filter.mp (t u)).2
      linarith only [m,f]
    have l := ih J q (R:=r/2) (by positivity) (fun i m ↦ p i (q.1 m))
      (fun i m ↦ b i (q.1 m)) (fun i m ↦ (Finset.mem_filter.mp m).2)
      (fun _ i _ j e ↦ d (q.1 i) (q.1 j) e)
    have w : ∑ i ∈ I \ J, (D i)^2 / dist z (X i) ≤ 8*r := by
      apply le_of_mul_le_mul_right _ (half_pos f)
      rw [Finset.sum_mul]
      have v : ∑ i ∈ I \ J, (D i)^2 ≤ (2*r)^2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun i _ _ ↦ sq_nonneg (D i))).trans (squares f.le p b j d)
      refine le_trans (Finset.sum_le_sum ?_) (v.trans (by nlinarith))
      intro i m
      obtain ⟨i₀,i₁⟩ := Finset.mem_sdiff.mp m
      have t : r/2 < dist z (X i) := lt_of_not_ge
        fun g ↦ i₁ (Finset.mem_filter.mpr ⟨i₀,g⟩)
      rw [div_mul_eq_mul_div,div_le_iff₀ ((half_pos f).trans t)]
      exact mul_le_mul_of_nonneg_left t.le (sq_nonneg _)
    rw [← Finset.sum_sdiff q.1]
    linarith only [w,l,h k u,show r=dist z (X k) from rfl]
end ExteriorKernel
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
