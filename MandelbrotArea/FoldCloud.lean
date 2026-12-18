module

public import MandelbrotArea.FoldSpacing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Extracting arbitrarily large groups at an arbitrarily small relative
scale when the number of centers is unbounded.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

@[expose] public def Grouped (U : Set ℂ) (r : ℝ) (q : ℕ) : Prop :=
  ∃ I : Finset ℂ, q < I.card ∧ (∀ x ∈ I, x ∈ U) ∧
    ∀ x ∈ I, ∀ y ∈ I, dist x y < r

public theorem cover_count (K : ℝ) (o : 0 < ε) (q : ℕ) :
    ∃ N : ℕ, ∀ {a : ℂ} {r : ℝ} {U : Set ℂ}, 0 < r → U.Finite →
      (∀ x ∈ U, dist x a ≤ K*r) → ¬Grouped U (ε*r) q →
      ∃ I : Finset ℂ, I.card ≤ N ∧ ∀ x ∈ U, x ∈ I := by
  classical
  obtain ⟨V,_,m,b⟩ := (isCompact_closedBall (0:ℂ) K).finite_cover_balls (half_pos o)
  let S := m.toFinset
  refine ⟨S.card*q,?_⟩
  intro a r U p f d h
  let W (x : ℂ) := (x-a)/(r:ℂ)
  let I (z : ℂ) := f.toFinset.filter fun x ↦ dist (W x) z < ε/2
  have t (z) (_ : z ∈ S) : (I z).card ≤ q := by
    by_contra! e
    refine h ⟨I z,e,fun _ j ↦ f.mem_toFinset.mp (Finset.mem_filter.mp j).1,?_⟩
    intro x u y v
    have l : dist (W x) (W y) < ε := by
      linarith only [(Finset.mem_filter.mp u).2,(Finset.mem_filter.mp v).2,
        dist_triangle_right (W x) (W y) z]
    unfold W at l
    rwa [dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
      Real.norm_of_nonneg p.le,div_lt_iff₀ p,← dist_eq_norm] at l
  refine ⟨S.biUnion I,(Finset.card_biUnion_le.trans (Finset.sum_le_sum t)).trans ?_,?_⟩
  · simp
  intro x u
  have l : W x ∈ closedBall (0:ℂ) K := by
    rw [mem_closedBall_zero_iff,show W x = _ from rfl,norm_div,Complex.norm_real,
      Real.norm_of_nonneg p.le,div_le_iff₀ p,← dist_eq_norm]
    exact d _ u
  obtain ⟨z,z'⟩ := mem_iUnion.mp (b l)
  obtain ⟨w,e⟩ := mem_iUnion.mp z'
  exact Finset.mem_biUnion.mpr ⟨z,m.mem_toFinset.mpr w,
    Finset.mem_filter.mpr ⟨f.mem_toFinset.mpr u,mem_ball.mp e⟩⟩

@[expose] public def roots (a : ℂ) (R : ℝ) (n : ℕ) : Set ℂ :=
  {t ∈ ball a R | critical n t = 0}

public lemma roots_finite (a : ℂ) (R : ℝ) (n : ℕ) : (roots a R n).Finite := by
  apply ((gleason n).aroots ℂ).toFinset.finite_toSet.subset
  intro x e
  exact Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
    ⟨(gleason_monic _).1.ne_zero,by rw [gleason_eval]; exact e.2⟩)

public lemma companion (k : 1 < I.card) (x : ℂ) : ∃ y ∈ I, y ≠ x := by
  by_contra! u
  exact k.not_ge (Finset.card_le_one.mpr (fun y m z t ↦ (u y m).trans (u z t).symm))

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
