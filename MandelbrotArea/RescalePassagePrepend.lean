module

public import MandelbrotArea.RescalePassageStep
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
# A first terminal contact or continuation by one step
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

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

@[expose] public def Event (a : ℂ) (n : ℕ) (D : ℝ) (k : ℕ) (K M ε : ℝ) :=
  ¬clear a (2*D) (n+1) ∨
    ∃ w, Accessible a w n K M ε ∧ ∃ j ≤ k, Route.Walk n (8*D) j a w

public theorem prepend (k : 1 ≤ K) (M : ℝ) (e : 0 < ε) :
    ∃ C T δ : ℝ, 1 ≤ C ∧ 1 ≤ T ∧ 0 < δ ∧
      ∀ {a x : ℂ} {n m : ℕ} {D : ℝ}, 0 < D → clear a (Circuit.width D) n →
        dist a x ≤ D → Event x n D m K M ε → Event a n D (m+1) C T δ := by
  obtain ⟨U,V,η,u,v,i,A⟩ := initial
  obtain ⟨W,Z,ι,_,_,r,_,B⟩ := step k M e
  refine ⟨max U W,max V Z,min η ι,u.trans (le_max_left _ _),v.trans (le_max_left _ _),
    lt_min i r,?_⟩
  intro a x n m D p g l h
  by_cases d : clear a (2*D) (n+1)
  case neg => exact Or.inl d
  right
  have t := Route.width (show 0 < 8*D by positivity)
  have b : 12*D ≤ Circuit.width D := by unfold Circuit.width;linarith only [t,p]
  have y : Route.reach*(8*D) ≤ Circuit.width D := by unfold Circuit.width;linarith only [t,p]
  rcases h with h|⟨w,H,j,q,X⟩
  · unfold clear at h
    push Not at h
    obtain ⟨z,v,i',k',o⟩ := h
    have T : z ∈ ball a (4*D) := mem_ball.mpr (by
      linarith only [dist_triangle z x a,mem_ball.mp v,l,dist_comm x a,p])
    have L : z ∈ ball a (Circuit.width D) := ball_subset_ball (by linarith only [b,p]) T
    have N : i' = n := (Nat.le_of_lt_succ k').antisymm
      (le_of_not_gt (fun w ↦ g z L i' w o))
    subst i'
    rw [critical_eq] at o
    obtain ⟨Y,J,E⟩ := Punctures.extend g L le_rfl o
    have U := A p (fun _ j ↦ g _ (ball_subset_ball b j)) d
      (Route.restrict J (ball_subset_ball b)) T E
    refine ⟨Y a,weaken U (le_max_left _ _) (le_max_left _ _) (min_le_left _ _),1,by omega,?_⟩
    apply Route.Walk.take (Route.restrict J (ball_subset_ball y))
      (by linarith only [mem_ball.mp T,p] : dist z a ≤ 8*D)
    rw [E]
    exact Route.Walk.stop z (Route.restrict J (ball_subset_ball' (by
      unfold Circuit.width;linarith only [t,p,mem_ball.mp T]))) E
  have P : x ∈ ball a (Circuit.width D) := mem_ball.mpr (by rw [dist_comm];linarith only [l,b,p])
  obtain ⟨Y,J,rfl⟩ := Punctures.extend g P le_rfl H.hit
  have V := B p (Route.restrict J (ball_subset_ball (by linarith only [p,b]))) d l H
  exact ⟨Y a,weaken V (le_max_right _ _) (le_max_right _ _) (min_le_right _ _),
    j+1,Nat.succ_le_succ q,Route.Walk.take (Route.restrict J (ball_subset_ball y))
      (by rw [dist_comm];linarith only [p,l]) X⟩

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
