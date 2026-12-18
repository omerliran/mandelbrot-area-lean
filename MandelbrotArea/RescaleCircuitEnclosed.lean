module

public import MandelbrotArea.RescaleCircuitDeep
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
# A center inside the filled set has a disk of controlled radius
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

public lemma room (p : 0 < D) (k : IsCompact S) (a : x ∈ solid S)
    (h : ∀ y ∈ S, D < dist y x) :
    closedBall x D ⊆ solid S := by
  have q := Envelope.closed S
  have v (y) (e : y ∈ closedBall x D) (i : y ∈ solid S) : y ∈ interior (solid S) := by
    by_contra j
    exact (h y (Envelope.rim k.isClosed ⟨subset_closure i,j⟩)).not_ge (mem_closedBall.mp e)
  have c : closedBall x D ⊆ interior (solid S) ∪ (solid S)ᶜ :=
    fun y e ↦ (em (y ∈ solid S)).imp_left (v y e)
  have r := (convex_closedBall x D).isPreconnected.subset_left_of_subset_union
    isOpen_interior q.isOpen_compl (disjoint_left.mpr fun _ b e ↦ e (interior_subset b))
    c ⟨x,mem_closedBall_self p.le,v _ (mem_closedBall_self p.le) a⟩
  exact r.trans interior_subset

public lemma centered (p : 0 < D) (v : S ⊆ closedBall c (L*D))
    (l : 1 ≤ L) (a : x ∈ solid S) : dist x c ≤ L*D := by
  rw [dist_eq_norm]
  have q := one_pos.trans_le l
  exact a (fun z ↦ z-c) (differentiable_id.sub (differentiable_const _)) _
    (by positivity) (fun y e ↦ (dist_eq_norm y c) ▸ mem_closedBall.mp (v e))

public lemma contact (p : 0 < D) (k : IsCompact S) (l : 1 ≤ L)
    (v : S ⊆ closedBall c (L*D)) (b : 1 ≤ B)
    (w : ∀ z ∈ S, clear z (8*D) (n+1))
    (u : ∀ z ∈ S, Contacts.Deep z n 2 ∧ ‖dyn z (n+1)‖ ≤ B)
    (a : x ∈ solid S) (j : i ≤ n) (e : critical i x = 0) :
    i = n ∧ FirstHit x n ∧ dist x c * ‖centerDerivative x n‖ ≤ L*B := by
  have g := exact_period (Envelope.compact k) (fun _ o ↦ (u _ (Envelope.rim k.isClosed o)).1)
    (fun z o y t ↦ w z (Envelope.rim k.isClosed o) z (mem_ball_self (by positivity))
      _ (t.trans (Nat.lt_succ_self n)))
  obtain rfl := j.antisymm (not_lt.mp fun t ↦ g _ t x a e)
  have r := room p k a (fun y h ↦ by
    by_contra! o
    exact w _ h x (mem_ball.mpr (by rw [dist_comm]; linarith)) _ (Nat.lt_succ_self i) e)
  have t : ∀ z ∈ sphere x D, ‖dyn z (i+1)‖ ≤ B := by
    intro z o
    exact r (sphere_subset_closedBall o) (fun t ↦ dyn t (i+1))
      (fun y ↦ (dyn_analytic y _).differentiableAt) _ (zero_le_one.trans b) (fun y h ↦ (u y h).2)
  have f : FirstHit x i := ⟨e,fun y h ↦ g y h _ a⟩
  refine ⟨rfl,f,?_⟩
  obtain ⟨G,rfl,m⟩ := Sublevel.exact_center f
  have z := LocalSize.multiple_bound (H:=G) (Nat.succ_pos i) (dvd_of_eq m)
    (mem_ball_self p) (zero_le_one.trans b)
    (by rw [m,Nat.div_self (Nat.succ_pos _),pow_one]; exact t)
  rw [dist_self] at z
  have Y := centered p v l a
  have X := one_pos.trans_le l
  rw [jac,m,Nat.add_sub_cancel] at z
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_left z X.le,
    mul_le_mul_of_nonneg_right Y (show 0 ≤ D*‖centerDerivative (central G).val i‖ by positivity)]

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
