module

public import MandelbrotArea.LocalCubicRateRemainder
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

/-!
# A surrounding set without early comparable visits bounds the center derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Rescaling Rescaling.Span Schottky Punctures Punctures.Contacts
variable {a : ℂ} {L K : ℝ} {S : Set ℂ}

public theorem ceiling (l : 1 ≤ L) (u : 0 < q) (v : 1 ≤ A) :
    ∃ K : ℝ, A ≤ K ∧ ∀ {S : Set ℂ} {c : ℂ} {D : ℝ} {n : ℕ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S → c ∈ S →
      (∀ y ∈ S, clear y (3*D) (n+1)) →
      (∀ y ∈ S, ∀ z ∈ ball y (2*D), Delayed z n q) →
      ‖dyn c (n+1)‖ ≤ A → ∀ x ∈ S, ‖dyn x (n+1)‖ ≤ K := by
  let B : ℝ := 4096*(q:ℝ)^3*(512*(L+2+1))^(16*q)
  obtain ⟨K,k,H⟩ := walk l (by unfold B; positivity : 0 < B) v
  refine ⟨K,k,?_⟩
  intro S c D n s p o m a g w h
  apply H p o m a _ h
  intro y b z t
  have j : clear z D (n+1) := fun x e ↦ g y b x (ball_subset_ball'
    (by linarith only [mem_ball.mp t] : D+dist z y ≤ 3*D) e)
  have f : dist c z ≤ (L+2)*D := by
    linarith only [dist_triangle c y z,mem_closedBall.mp (o b),mem_ball.mp t,
      dist_comm c y,dist_comm y z]
  exact delayed s j p (by linarith only [l]) f u (w y b z t)

public theorem enclosure (l : 1 ≤ L) (u : 0 < q) (v : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {S : Set ℂ} {c a : ℂ} {D : ℝ} {n m : ℕ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (3*D) (n+1)) →
      (∀ y ∈ S, ∀ z ∈ ball y (2*D), Delayed z n q) →
      ‖dyn c (n+1)‖ ≤ A → a ∈ solid S → m ≤ n → critical m a = 0 →
      (∀ x ∈ solid S, ∀ j < m, critical j x ≠ 0) →
      dist a c * ‖centerDerivative a m‖ ≤ K := by
  obtain ⟨M,h,F⟩ := ceiling l u v
  have b := v.trans h
  have t : 1 ≤ 4096*(q:ℝ)^3 := by
    linarith only [one_le_pow₀ (by exact_mod_cast u : 1 ≤ (q:ℝ)) (n:=3)]
  refine ⟨L*(M*(4096*(q:ℝ)^3)),by positivity,?_⟩
  intro S c a D n m s p o g k y z w d j i e X
  have Y := Circuit.room p k j (fun x r ↦ by
    by_contra! f
    exact z x r a (mem_ball.mpr (by rw [dist_comm];linarith only [p,f])) _
      (Nat.lt_succ_of_le i) e)
  have r := remainder k j e X u (fun x a ↦ w x a x (mem_ball_self (by positivity)))
  apply Barrier.cost p l t b (Circuit.centered p o l j) ⟨e,X _ j⟩ i r
  intro x h
  exact Y (sphere_subset_closedBall h) (fun a ↦ dyn a (n+1))
    (fun y ↦ (dyn_analytic y _).differentiableAt) _ (zero_le_one.trans b)
    (F s p o g y z w d)

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
