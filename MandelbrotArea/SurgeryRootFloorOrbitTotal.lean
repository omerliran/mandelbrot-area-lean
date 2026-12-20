module

public import MandelbrotArea.SurgeryRootFloorOrbitAlong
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
# The sum of all local concentration thresholds
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

variable {α β γ : ℝ} {J : Finset ℤ}

variable {F : Finset ℂ} {V₀ : Set ℂ}

/-- Order any finite collection along a single forward trajectory
beginning with its earliest member. -/
public lemma heavy_order (s : InfiniteReturns c) (p : F.Nonempty)
    (f : ∀ x ∈ F, ¬Light c x) :
    ∃ x ∈ F, ∃ j : ℂ → ℕ, ∀ y ∈ F, point c x (j y) = y := by
  obtain ⟨a,b⟩ := p
  obtain ⟨Z,H⟩ := heavy_past s (f _ b)
  have q (y : ℂ) : ∃ t, y ∈ F → path c a Z t = y := by
    by_cases w : y ∈ F
    · obtain ⟨t,l⟩ := H.all_heavy s (f _ b) (f _ w)
      exact ⟨t,fun _ ↦ l⟩
    exact ⟨0,fun u ↦ (w u).elim⟩
  choose t g using q
  obtain ⟨x,k,m⟩ := F.exists_min_image t ⟨a,b⟩
  refine ⟨x,k,fun y ↦ (t y - t x).toNat,?_⟩
  intro y l
  have r := H.action (t x) (t y - t x).toNat
  have := m y l
  rw [show t x + ((t y - t x).toNat:ℤ) = t y by omega,g y l,g x k] at r
  exact r.symm

/-- A global finite budget, even if all the witnessing sequences
of cutoff times are different. -/
public theorem mass_total (s : InfiniteReturns c) (a : ℂ → ℝ)
    (f : ∀ x ∈ F, 0 < a x ∧ ¬ Limited c x (a x)) :
    ∑ x ∈ F, a x ≤ 18 := by
  rcases F.eq_empty_or_nonempty with rfl|p
  · simp
  have h (y) (t : y ∈ F) : ¬Light c y := fun g ↦ (f y t).2 (g _ (f y t).1)
  obtain ⟨x,l,j,q⟩ := heavy_order s p h
  obtain ⟨z,_,m⟩ := F.exists_max_image j p
  have v := h _ l
  have w := from_point_pos c x (j z)
  have B := orbit_mass s (heavy_mem s v) (j z)
  have T (y) (t : y ∈ F) : a y ≤ 18/from_point c x (j z)*‖mulAt c x (j y)‖⁻¹ := by
    by_contra! r
    have H := B.along s v (by positivity) (j y) _ r
    rw [q y t] at H
    exact (f y t).2 H
  have d : F.image j ⊆ Finset.range (j z+1) := by
    intro y t
    obtain ⟨u,e,rfl⟩ := Finset.mem_image.mp t
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (m _ e))
  have J : InjOn j (F:Set ℂ) := by
    intro y t u e k
    exact (q y t).symm.trans ((congrArg (point c x) k).trans (q u e))
  have K : (∑ y ∈ F.image j, ‖mulAt c x y‖⁻¹) ≤ from_point c x (j z) :=
    Finset.sum_le_sum_of_subset_of_nonneg d (fun _ _ _ ↦ by positivity)
  rw [Finset.sum_image J] at K
  apply le_trans (Finset.sum_le_sum T)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left K (by positivity : 0 ≤ 18/from_point c x (j z))).trans_eq
    (div_mul_cancel₀ _ w.ne')

end
end MandelbrotArea.Periods.Surgery.RootFloor
