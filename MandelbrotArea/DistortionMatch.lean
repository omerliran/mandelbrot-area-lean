module

public import MandelbrotArea.DistortionGain
import Mathlib.Combinatorics.Hall.Finite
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
# A distinct parameter for each preimage at its own scale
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

open LocalSize
variable {δ : ℝ}

variable {J : ℝ} {α : Type*}


/-- In a finite set, a closed threshold can be replaced by a slightly
larger open one. This avoids losing a factor on boundary contacts. -/
public lemma shrink (a : ℂ) (E : Finset ℂ) (p : 0 < R) (q : 0 < J)
    (b₀ : 0 ≤ B) (d : B < R*J) :
    ∃ r, 0 < r ∧ r ≤ R ∧ B < r*J ∧ ∀ x ∈ E, x ∈ ball a r → dist a x * J ≤ B := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨R,p,le_rfl,d,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨r,u,v,w,t⟩ := ih
    by_cases h : x ∈ ball a r → dist a x * J ≤ B
    · exact ⟨r,u,v,w,fun y j ↦ by
        rcases Finset.mem_insert.mp j with rfl|l
        · exact h
        exact t y l⟩
    push Not at h
    have l : 0 < dist a x := pos_of_mul_pos_left (b₀.trans_lt h.2) q.le
    have b := mem_ball.mp h.1
    rw [dist_comm] at b
    refine ⟨dist a x,l,b.le.trans v,h.2,?_⟩
    intro y j z
    rcases Finset.mem_insert.mp j with rfl | k
    · simp [mem_ball,dist_comm] at z
    exact t y k (ball_subset_ball b.le z)

@[expose] public def preCost (a : ℂ) (n : ℕ) (z : ℂ) :=
  202752*π*(‖dyn a n‖*‖z‖)

/-- A simultaneous injection, with contact distance bounded separately
for each preimage. The proof uses Hall's theorem on nested disks. -/
public theorem match_one [Finite α] (p : 0 < R) (v : FirstHit a n) (q : 0 < m)
    (u : clear a R m) (Z : α → ℂ) (k : Injective Z)
    (r : ∀ j, (quad a)^[m] (Z j) = 0)
    (b : ∀ j, preCost a n (Z j) < R*‖centerDerivative a n‖) :
    ∃ L : α → ℂ, Injective L ∧ ∀ j, L j ∈ nearby a R (n+m) ∧
      dist a (L j)*‖centerDerivative a n‖ ≤ preCost a n (Z j) := by
  classical
  let J := ‖centerDerivative a n‖
  have y : 0 < J := norm_pos_iff.mpr (centerDerivative_ne v.hit v.earlier)
  let V := fun j ↦ (nearby a R (n+m)).filter (fun x ↦ dist a x * J ≤ preCost a n (Z j))
  suffices ∃ L : α → ℂ, Injective L ∧ ∀ j, L j ∈ V j by
    obtain ⟨L,l,t⟩ := this
    exact ⟨L,l,fun j ↦ Finset.mem_filter.mp (t j)⟩
  refine (Finset.all_card_le_biUnion_card_iff_existsInjective' V).mp ?_
  intro S
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp
  obtain ⟨j,e,w⟩ := S.exists_max_image (fun i ↦ preCost a n (Z i)) h
  obtain ⟨s,d,o,f,t⟩ := shrink a (nearby a R (n+m)) p y
    (show 0 ≤ preCost a n (Z j) by unfold preCost; positivity) (b j)
  rw [← Finset.card_image_of_injective S k]
  refine (sign_count d v.hit q (fun x g ↦ u x (ball_subset_ball o g)) (S.image Z) ?_ ?_).trans ?_
  · intro z l
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
    exact r i
  · intro z l
    obtain ⟨i,g,rfl⟩ := Finset.mem_image.mp l
    exact (w i g).trans_lt f
  · apply Finset.card_le_card
    intro x l
    obtain ⟨g,m⟩ := nearby_iff.mp l
    have a' := nearby_iff.mpr ⟨ball_subset_ball o g,m⟩
    exact Finset.mem_biUnion.mpr ⟨j,e,Finset.mem_filter.mpr ⟨a',t x a' g⟩⟩

/-- Vary depth, keeping distinct representatives. A mark is specified
by its depth and its dynamical coordinate. -/
public theorem match_all [Finite α] (p : 0 < R) (v : FirstHit a n) (u : clear a R m)
    (i : α → ℕ) (Z : α → ℂ) (k : Injective (fun j ↦ (i j,Z j)))
    (l : ∀ j, 0 < i j ∧ i j ≤ m) (r : ∀ j, (quad a)^[i j] (Z j) = 0)
    (b : ∀ j, preCost a n (Z j) < R*‖centerDerivative a n‖) :
    ∃ L : α → ℂ, Injective L ∧ ∀ j, L j ∈ nearby a R (n+i j) ∧ L j ≠ a ∧
      dist a (L j)*‖centerDerivative a n‖ ≤ preCost a n (Z j) := by
  classical
  let A := fun d ↦ {j // i j = d}
  have ε : ∀ d : ℕ, ∃ F : A d → ℂ, Injective F ∧ ∀ j : A d,
      F j ∈ nearby a R (n+d) ∧ dist a (F j)*‖centerDerivative a n‖ ≤ preCost a n (Z j) := by
    intro d
    rcases isEmpty_or_nonempty (A d) with e|j0
    · exact ⟨fun _ ↦ 0,fun j ↦ isEmptyElim j,fun j ↦ isEmptyElim j⟩
    obtain ⟨j⟩ := j0
    have h := l (j : A d)
    rw [j.property] at h
    have s : Injective (fun j : A d ↦ Z j) :=
      fun x y e ↦ Subtype.ext (k (Prod.ext (x.property.trans y.property.symm) e))
    exact match_one p v h.1 (fun x y t w ↦ u x y t (w.trans_le h.2))
      _ s (fun z ↦ by have o := r z; rwa [z.property] at o) (fun z ↦ b z)
  choose F f g using ε
  let L := fun j ↦ F (i j) ⟨j,rfl⟩
  have h (j) : L j ∈ nearby a R (n+i j) ∧
      dist a (L j)*‖centerDerivative a n‖ ≤ preCost a n (Z j) := g _ ⟨j,rfl⟩
  refine ⟨L,?_,fun j ↦ ⟨(h j).1,?_,(h j).2⟩⟩
  · intro j z e
    have s : i j = i z := by
      by_contra w
      exact Finset.disjoint_left.mp (nearby_disjoint u (l j).2 (l z).2 w)
        (h j).1 (by rw [e]; exact (h z).1)
    have g (d : ℕ) (w : i j = d) : L j = F d ⟨j,w⟩ := by subst d; rfl
    have t : F (i z) ⟨j,s⟩ = F (i z) ⟨z,rfl⟩ := (g _ s).symm.trans e
    exact congrArg Subtype.val (f _ t)
  · intro e
    have d := nearby_disjoint (n:=n) u (Nat.zero_le _) (l j).2 (l j).1.ne
    exact Finset.disjoint_left.mp d (nearby_iff.mpr ⟨mem_ball_self p,
      by rw [Nat.add_zero]; exact v.hit⟩) (by have a' := (h j).1; rwa [e] at a')

end
end MandelbrotArea.Periods.Distortion
