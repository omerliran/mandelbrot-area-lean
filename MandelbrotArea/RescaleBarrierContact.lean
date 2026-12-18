module

public import MandelbrotArea.RescaleBarrierCost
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
# An enclosed center forces bounded score or a small earlier derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Barrier
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S : Set ℂ}

/-- The period q+1 is minimal among the centers in the filled set.
The earlier proximity constant C is independent of the derivative cutoff K. -/
public theorem contact (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∃ M : ℝ, 0 < M ∧
    ∀ {c a : ℂ} {n q : ℕ} {D : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < D → S ⊆ closedBall c (L*D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (6*D) (n+1)) → Shielded c n B →
      a ∈ solid S → q ≤ n → critical q a = 0 →
      (∀ x ∈ solid S, ∀ j < q, critical j x ≠ 0) →
      dist a c * ‖centerDerivative a q‖ ≤ M ∨
        ∃ i < q, (n+1)%(q+1) = i+1 ∧ AtScale c i n C ∧ K*‖dyn c (i+1)‖ < 1 := by
  obtain ⟨C,t,G⟩ := remainder l b
  obtain ⟨U,u,F⟩ := reach l b
  let A := 1+256*(1+U*(32*(L+1)*10^121))*U
  have y := b.trans u
  have v : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨C,t,?_⟩
  intro K k
  obtain ⟨T,r,W⟩ := G K k
  refine ⟨L*(A*T),by positivity,?_⟩
  intro c a n q D S s p z g m j f h o i e X
  rcases W s p z g m j f h o i e X with R|R
  · left
    have Y := Circuit.room p m o (fun x q ↦ by
      by_contra! w
      exact f x q a (mem_ball.mpr (by rw [dist_comm];linarith only [p,w])) _
        (Nat.lt_succ_of_le i) e)
    have M : ∀ y ∈ S, clear y (3*D) (n+1) :=
      fun a j x t ↦ f a j x (ball_subset_ball (by linarith only [p]) t)
    apply cost p l r v (Circuit.centered p z l o) ⟨e,X a o⟩ i R
    intro x w
    refine Y (sphere_subset_closedBall w) (fun a ↦ dyn a (n+1))
      (fun y ↦ (dyn_analytic y _).differentiableAt) _ (zero_le_one.trans v) ?_
    intro a q
    have Z := F s p z g M le_rfl j q (shield h)
    have Q : clear a D (n+1) := fun x t ↦ M a q x (ball_subset_ball (by linarith only [p]) t)
    exact (slope s p l (by rw [dist_comm];exact mem_closedBall.mp (z q)) Q y Z le_rfl).trans
      (le_add_of_nonneg_left zero_le_one)
  exact Or.inr R

end Barrier

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
