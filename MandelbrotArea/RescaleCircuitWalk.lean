module

public import MandelbrotArea.RescaleCircuitMesh
public import MandelbrotArea.RouteObstruction
public import MandelbrotArea.RamifiedLocal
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
# Lifting a marked preimage across a disk that omits only shorter periods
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

/-- No sequence of the specified length reaches the diagonal via the next mark. -/
@[expose] public def freeWalk (c z : ℂ) (n : ℕ) (D : ℝ) (k : ℕ) :=
  ∀ j ≤ k, ¬Route.Walk n (8*D) j c (quad c z)

@[expose] public def width (D : ℝ) := 2*(Route.reach*(8*D))

public lemma lift (p : 0 < D) (h : clear a (width D) n) (e : (quad a)^[n+1] z = 0)
    (u : freeWalk a z n D (m+1)) :
    ∃ f, Pull a (8*D) (n+1) f ∧ f a = z ∧
      ∀ x ∈ closedBall a D, freeWalk x (f x) n D m := by
  have b : 0 < 8*D := by positivity
  have t : 8*D ≤ Route.reach*(8*D) :=
    le_mul_of_one_le_left b.le (by linarith only [Route.reach_large])
  have l : 8*D ≤ width D := by unfold width;linarith only [t,b]
  obtain ⟨g,k,w⟩ := moving h le_rfl (show (quad a)^[n] (quad a z) = 0 from e)
    (b.trans_le l)
  have P : Pull a (Route.reach*(8*D)) n g := Route.restrict k
    (ball_subset_ball (by unfold width;linarith only [b,t]))
  have J : Pull a (8*D) n g := Route.restrict k (ball_subset_ball l)
  have X (x) (v : x ∈ ball a (8*D)) : g x ≠ x := by
    intro r
    have q := mem_ball.mp v
    have F : Pull x (Route.reach*(8*D)) n g := Route.restrict k
      (ball_subset_ball' (by unfold width;linarith only [q,t]))
    apply u 1 (by omega)
    rw [← w]
    apply Route.Walk.take P q.le
    rw [r]
    exact Route.Walk.stop x F r
  have Z (x) (v : x ∈ ball a (8*D)) := sub_ne_zero.mpr (X x v)
  obtain ⟨y,d,_,r⟩ := (J.ana.fun_sub analyticOnNhd_id).exists_root Z (by decide : (2:ℕ) ≠ 0)
  obtain ⟨f,q,i,j⟩ : ∃ f : ℂ → ℂ, Pull a (8*D) (n+1) f ∧ f a = z ∧
      ∀ t ∈ ball a (8*D), g t - t = f t^2 := by
    have E := r a (mem_ball_self b)
    rw [w,quad,add_sub_cancel_right] at E
    rcases eq_or_eq_neg_of_sq_eq_sq z (y a) E with g₀|g₀
    · exact ⟨y,J.down y d r,g₀.symm,r⟩
    have W : ∀ t ∈ ball a (8*D), g t-t = (-y) t^2 := by simpa only [Pi.neg_apply,neg_sq] using r
    exact ⟨-y,J.down (-y) d.neg W,g₀.symm,W⟩
  refine ⟨f,q,i,?_⟩
  intro x v j' o H
  have c : x ∈ ball a (8*D) := closedBall_subset_ball (by linarith) v
  rw [quad,← j x c,sub_add_cancel] at H
  apply u (j'+1) (Nat.succ_le_succ o)
  rw [← w]
  exact Route.Walk.take P (mem_ball.mp c).le H

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
