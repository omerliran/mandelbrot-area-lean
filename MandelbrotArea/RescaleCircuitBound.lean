module

public import MandelbrotArea.RescaleCircuitExact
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
# Bounds on a regular disk with a nearby nonattracting reference point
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

/-- The reference point need not lie in the current disk. -/
public theorem nearby (l : 1 ≤ L) (b : 0 < A) :
    ∃ P : ℝ, 0 < P ∧ ∀ {c a : ℂ} {n : ℕ} {D : ℝ} {f : ℂ → ℂ},
      c ∉ attracting → 0 < D → dist a c ≤ L*D → Pull a (8*D) (n+1) f →
      (∀ x ∈ closedBall a (3*D), Spaced x (f x) n 1) → ‖mulAt a (f a) (n+1)‖ ≤ A →
      ∀ x ∈ closedBall a D, ‖mulAt x (f x) (n+1)‖ ≤ P := by
  have s : 0 ≤ L+2 := by linarith
  obtain ⟨o,w⟩ := low_limits s
  let C := 10^60*1/low (L+2)
  have g : 0 < C := by unfold C; positivity
  let M := C*A+1
  have i : 1 < M := lt_add_of_pos_left _ (by positivity)
  refine ⟨Real.exp (2*Real.log M*1)*A,by positivity,?_⟩
  intro c a n D f h p u j e q y r
  have Q : ∀ x ∈ closedBall a (3*D), Ramified.comparable x (f x) (n+1) 1 := by
    intro x k
    have F : Spaced x (f x) n 1 := e x k
    rintro (_|t) v
    · simp
    rw [one_mul]
    exact (one_mul _).symm.le.trans (F t (Nat.lt_of_succ_lt_succ v))
  have G : ∀ x ∈ ball a (2*D), 1 ≤ C*‖Ramified.slope id f (n+1) x‖ := by
    intro x t
    have v : dist a x < 2*D := by rwa [mem_ball,dist_comm] at t
    have E : ball x D ⊆ closedBall a (3*D) :=
      (ball_subset_ball' (by linarith only [mem_ball.mp t] :
        D+dist x a ≤ 3*D)).trans ball_subset_closedBall
    have F : ball x D ⊆ ball a (8*D) :=
      E.trans (closedBall_subset_ball (by linarith only [p]))
    refine Ramified.no_small (n:=n+1) s h p (by
      linarith only [v,u,dist_triangle c a x,dist_comm a c])
      ((Ramified.regular_slope j).mono F) (fun _ z ↦ Ramified.regular_at j (F z)) ?_
    intro z m d
    exact (Q z (E m)).outside le_rfl o (by linarith only [w,o]) d (Nat.succ_pos _)
      (j.ends _ (F m)) (j.simple_root (Nat.succ_pos _) (F m))
  have a₀ : ‖Ramified.slope id f (n+1) a‖ ≤ A := q
  have V : ball a (2*D) ⊆ ball a (8*D) := ball_subset_ball (by linarith only [p])
  apply le_trans (harnack (by positivity : 0 < 2*D) g i
    ((Ramified.regular_slope j).mono V) G
    ((mul_le_mul_of_nonneg_left a₀ g.le).trans (le_add_of_nonneg_right zero_le_one))
    (z:=y) (closedBall_subset_ball (by linarith only [p]) r) (T:=1) ?_)
  · exact mul_le_mul_of_nonneg_left a₀ (Real.exp_pos _).le
  rw [dist_comm]
  linarith only [mem_closedBall.mp r]

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
