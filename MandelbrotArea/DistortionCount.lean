module

public import MandelbrotArea.DistortionSigns
import Mathlib.Algebra.BigOperators.Ring.Finset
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

/-!
# Counting nearby centers with two moving signs
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

open Renorm.Visits
variable {G : ℂ → ℂ} {R : ℝ} {H : ↑components} {E : Finset ℂ}

open Schottky


/-- Double counting with uniform lower and upper bounds. -/
public lemma twice {α β : Type*} (T : Finset α) (S : Finset β) (P : α → β → Prop)
    [∀ z x, Decidable (P z x)]
    (l : ∀ z ∈ T, 2 ≤ (S.filter (P z)).card)
    (u : ∀ x ∈ S, (T.filter (fun z ↦ P z x)).card ≤ 2) : T.card ≤ S.card := by
  have k : (∑ _z ∈ T, 2) ≤ (∑ _x ∈ S, 2 : ℕ) := by
    refine (Finset.sum_le_sum l).trans ?_
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro x y
    simpa only [Finset.card_filter] using u x y
  simpa using k

public lemma square_pair (T : Finset ℂ) (u : ∀ z ∈ T, ∀ w ∈ T, z^2 = w^2) :
    T.card ≤ 2 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨z,k⟩
  · simp
  have j : T ⊆ {z,-z} := by
    intro w l
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      sq_eq_sq_iff_eq_or_eq_neg.mp (u w l z k)
  refine (Finset.card_le_card j).trans ?_
  exact (Finset.card_insert_le _ _).trans (by simp)

/-- Agreement of the squared lifts anywhere in the disk propagates
back to the marked parameter. -/
public lemma square_agreement (p : 0 < R) (q : 0 < m) (u : clear a R m)
    (h : Pull a R m F) (k : Pull a R m G) (y : x ∈ ball a R)
    (e : F x ^ 2 = G x ^ 2) : F a ^ 2 = G a ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with s | s
  · rw [h.unique k u le_rfl y s (mem_ball_self p)]
  rw [h.unique (reflected k q) u le_rfl y s (mem_ball_self p),Pi.neg_apply,neg_sq]

/-- Every small preimage at a common depth counts, regardless of the
number of roots of the original return polynomial in the disk. -/
public theorem sign_count (p : 0 < R) (v : critical n a = 0) (q : 0 < m)
    (u : clear a R m) (T : Finset ℂ)
    (r : ∀ z ∈ T, (quad a)^[m] z = 0)
    (b : ∀ z ∈ T, 202752*π*(‖dyn a n‖*‖z‖) < R*‖centerDerivative a n‖) :
    T.card ≤ (nearby a R (n+m)).card := by
  classical
  choose! G h t using fun z e ↦ Punctures.extend u (mem_ball_self p) le_rfl (r z e)
  apply twice T _ (fun z x ↦ critical n x ^ 2 = G z x ^ 2)
  · intro z e
    by_contra! w
    apply (b z e).not_ge
    rw [← t z e]
    refine sign_bound p v q u (h z e) ?_ (Nat.le_of_lt_succ w)
    intro x y k
    exact Finset.mem_filter.mpr ⟨k.elim (late (h z e) y) (late (reflected (h z e) q) y),
      sq_eq_sq_iff_eq_or_eq_neg.mpr k⟩
  · intro x y
    refine square_pair _ ?_
    intro z e w d
    obtain ⟨l,r⟩ := Finset.mem_filter.mp e
    obtain ⟨j,s⟩ := Finset.mem_filter.mp d
    rw [← t z l,← t w j]
    exact square_agreement p q u (h z l) (h w j)
      (nearby_iff.mp y).1 (r.symm.trans s)

/-- At two distinct admissible depths no parameter can occur twice. -/
public theorem nearby_disjoint (u : clear a R m) (l : i ≤ m) (k : j ≤ m)
    (d : i ≠ j) : Disjoint (nearby a R (n+i)) (nearby a R (n+j)) := by
  rw [Finset.disjoint_left]
  intro x h s
  have v (i : ℕ) (e : x ∈ nearby a R (n+i)) : (quad x)^[i] (critical n x) = 0 := by
    rw [critical_eq,← iterate_add_apply,add_comm,← critical_eq]
    exact (nearby_iff.mp e).2
  have t := (nearby_iff.mp h).1
  rcases d.lt_or_gt with a | a
  · exact depth_lt u t a k (v _ h) (v _ s)
  exact depth_lt u t a l (v _ s) (v _ h)

/-- Aggregate all depths. The sum counts actual distinct parameters. -/
public theorem delayed_count (p : 0 < R) (v : critical n a = 0) (u : clear a R m)
    (I : Finset ℕ) (T : ℕ → Finset ℂ) (l : ∀ i ∈ I, 0 < i ∧ i ≤ m)
    (r : ∀ i ∈ I, ∀ z ∈ T i, (quad a)^[i] z = 0)
    (b : ∀ i ∈ I, ∀ z ∈ T i, 202752*π*(‖dyn a n‖*‖z‖) < R*‖centerDerivative a n‖) :
    ∃ E : Finset ℂ, (∑ i ∈ I, (T i).card) ≤ E.card ∧
      ∀ x ∈ E, x ∈ ball a R ∧ ∃ i ∈ I, critical (n+i) x = 0 := by
  classical
  let S := fun i ↦ nearby a R (n+i)
  refine ⟨I.biUnion S,?_,?_⟩
  · have w : (I : Set ℕ).PairwiseDisjoint S :=
      fun i y j h d ↦ nearby_disjoint u (l i y).2 (l j h).2 d
    rw [Finset.card_biUnion w]
    refine Finset.sum_le_sum ?_
    intro i y
    exact sign_count p v (l i y).1 (fun x e j d ↦ u x e j (d.trans_le (l i y).2))
      _ (r i y) (b i y)
  · intro x e
    obtain ⟨i,y,j⟩ := Finset.mem_biUnion.mp e
    exact ⟨(nearby_iff.mp j).1,i,y,(nearby_iff.mp j).2⟩

end
end MandelbrotArea.Periods.Distortion
