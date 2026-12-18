module

public import MandelbrotArea.RescaleBranchMark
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
# A single marked branch suffices to transport the critical inequalities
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

namespace Branch
open Powers
variable {C L : ℝ}

public lemma Mark.comparable (h : Mark c z n A B) (a : 1 ≤ A) (b : 8000*A ≤ B) :
    Ramified.comparable c z (n+1) 1 := by
  have u := (h.good le_rfl b).spread h.nonzero (one_pos.trans_le a)
  rintro (_|i) l
  · simp
  rw [one_mul]
  exact (le_mul_of_one_le_left h.nonzero.le (show 1 ≤ 4000*A by linarith only [a])).trans
    (u i (Nat.lt_of_succ_lt_succ l))

public lemma Mark.further (h : Mark c z n A B) (a : 1 ≤ A) (k : 1 ≤ K)
    (b : 8000*(A+K) ≤ B) : Spaced c z n K := by
  have t := (h.good (show A ≤ A+K by linarith only [k]) b).spread h.nonzero (by linarith)
  exact fun i l ↦ (mul_le_mul_of_nonneg_right
    (by linarith only [a,k] : K ≤ 4000*(A+K)) h.nonzero.le).trans (t i l)

public theorem travel (a : 1 ≤ A) (d : 0 ≤ L) (q : 1 ≤ T) :
    ∃ B C : ℝ, 1 ≤ B ∧ T ≤ C ∧ ∀ {c : ℂ} {n : ℕ} {R D r : ℝ} {f},
      c ∉ attracting → Pull c R (n+1) f → 0 < D → r+7*D ≤ R → R ≤ L*D →
      Mark c (f c) n A B → ∀ x ∈ closedBall c r, Good x (f x) n C := by
  have g := one_pos.trans_le a
  obtain ⟨P,U,p,_,w⟩ := Ramified.travel d (by positivity : 0 < 4*A) le_rfl
  let C := A+T+2*P
  have u : 1 ≤ C := by unfold C; linarith only [p,a,q]
  have v : 0 < C := one_pos.trans_le u
  obtain ⟨K,k,o⟩ := spacing L (by linarith only [u] : 1 ≤ 20000*C)
  let B := 8000*(A+K+C)
  have e : 8000*A ≤ B := by unfold B; linarith only [k,v]
  refine ⟨B,C,by linarith only [e,a],by unfold C; linarith only [p,g],?_⟩
  intro c n R D r f s h i l m b x y
  have r₀ : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp y)
  have z : closedBall c r ⊆ ball c R := closedBall_subset_ball (by linarith only [l,i])
  have F := o (r:=r) h i (by linarith only [l,i]) (by linarith only [l,i,m])
    (b.further a k (by unfold B; linarith only [v]))
  apply constant (convex_closedBall c r).isPreconnected (mem_closedBall_self r₀) y v
    (fun t j ↦ (h.ana t (z j)).continuousAt)
    (fun _ j ↦ h.simple_root (Nat.succ_pos n) (z j))
    (fun t j ↦ h.ends t (z j)) F
  · intro t j
    have Y := w s (Nat.succ_pos n) h i l m (b.comparable a e)
      ((b.good le_rfl e).weight b.nonzero g).2 j
    unfold C
    linarith only [Y.2,a,q]
  exact b.good (by unfold C; linarith only [q,p]) (by unfold B; linarith only [a,k])

end Branch

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
