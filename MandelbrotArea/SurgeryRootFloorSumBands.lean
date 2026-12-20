module

public import MandelbrotArea.SurgeryRootFloorTimedPrefix
public import MandelbrotArea.SurgeryVariableDiskBlock
public import MandelbrotArea.RimReturnGapVisitHit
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

/-!
# From uniform counts at each derivative scale to a total
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

/-- A count on each dyadic band controls the sum, even when the
number of occupied bands is unbounded. -/
public lemma sum_from_bands (F : ℕ → ℝ) (N : ℕ)
    (p : ∀ i ∈ I, 0 < F i) (h : ∀ {J : Finset ℕ} {a : ℝ}, J ⊆ I →
      0 < a → (∀ j ∈ J, a ≤ F j ∧ F j ≤ 2*a) → J.card ≤ N)
    (d : 0 ≤ D) (u : ∀ i ∈ I, F i ≤ D) : ∑ i ∈ I, F i ≤ 2*N*D := by
  induction I using Finset.strongInductionOn generalizing D with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with e|g
    · rw [e,Finset.sum_empty]
      positivity
    obtain ⟨l,b,w⟩ := I.exists_max_image F g
    have a := p l b
    let P (i : ℕ) := F i < F l / 2
    have o : I.filter P ⊂ I := by
      refine ⟨Finset.filter_subset ..,fun v ↦ ?_⟩
      have r : F l < F l / 2 := (Finset.mem_filter.mp (v b)).2
      linarith only [r,a]
    have v := ih (I.filter P) o (fun i t ↦ p i (o.1 t))
      (fun j y z ↦ h (Finset.Subset.trans j o.1) y z) (half_pos a).le
      (fun i t ↦ (show F i < F l/2 from (Finset.mem_filter.mp t).2).le)
    have y : (I.filter (fun i ↦ ¬P i)).card ≤ N := by
      apply h (Finset.filter_subset ..) (half_pos a)
      intro j t
      obtain ⟨e,r⟩ := Finset.mem_filter.mp t
      exact ⟨le_of_not_gt r,by linarith only [w _ e]⟩
    have U := Finset.sum_le_card_nsmul (I.filter (fun i ↦ ¬P i)) F (F l)
      (fun j t ↦ w _ (Finset.mem_filter.mp t).1)
    rw [nsmul_eq_mul] at U
    have z := U.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr y) a.le)
    rw [← Finset.sum_filter_add_sum_filter_not I P F]
    linarith only [v,z,mul_le_mul_of_nonneg_left (u l b) (Nat.cast_nonneg (α:=ℝ) N)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
