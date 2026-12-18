module

public import MandelbrotArea.RescaleCircuitFill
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
# Uniform estimates in neighborhoods of the filled set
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

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

public lemma adjoin (p : 0 < D) (g : IsPreconnected S) (w : y ∈ S)
    (u : S ⊆ closedBall c (L*D)) (r : ∀ z ∈ S, clear z (9*D) m) :
    IsPreconnected (S ∪ closedBall y D) ∧
    S ∪ closedBall y D ⊆ closedBall c ((L+1)*D) ∧
    ∀ z ∈ S ∪ closedBall y D, clear z (8*D) m := by
  refine ⟨g.union y w (mem_closedBall_self p.le) (convex_closedBall y D).isPreconnected,?_,?_⟩
  · rintro z (a|a) <;> rw [mem_closedBall]
    · linarith only [mem_closedBall.mp (u a),p]
    linarith only [mem_closedBall.mp (u w),mem_closedBall.mp a,dist_triangle z y c]
  rintro z (a|a) t b
  · exact r z a t (ball_subset_ball (by linarith only [p]) b)
  exact r y w t (mem_ball.mpr (by
    linarith only [mem_closedBall.mp a,mem_ball.mp b,dist_triangle t z y]))

public theorem extend (l : 1 ≤ L) (b : 1 ≤ A) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ K : ℝ, 1 ≤ K → ∃ B : ℝ, 1 ≤ B ∧
      ∀ {c : ℂ} {n : ℕ} {D : ℝ} {S : Set ℂ}, c ∉ attracting → 0 < D →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n B →
      IsPreconnected S → c ∈ S → S ⊆ closedBall c (L*D) →
      (∀ x ∈ S, clear x (9*D) (n+1)) →
      ∀ y ∈ S, ∀ z ∈ closedBall y D, Contacts.Deep z n K ∧ ‖dyn z (n+1)‖ ≤ T := by
  obtain ⟨T,t,R⟩ := deep (by linarith only [l] : 1 ≤ L+1) b
  refine ⟨T,t,?_⟩
  intro K g
  obtain ⟨B,a,J⟩ := R K g
  refine ⟨B,a,?_⟩
  intro c n D S s p m h i v u r y j z e
  obtain ⟨w,a',o⟩ := adjoin p i j u r
  exact J s p m h w (Or.inl v) a' o z (Or.inr e)

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
