module

public import MandelbrotArea.PackedTuples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Polynomially bounded updates

Composition, projections and arithmetic are sufficient for the
polynomial iterations used in the grid. A bound on encoded values
allows iteration without any recursion in the resulting expression.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

variable {X Y Z : Type} [Format X] [Format Y] [Format Z]

public structure PositiveBound (P : ℕ → Prop) where
  exponent : ℕ
  pos : 0 < exponent
  bound : P exponent

public structure Update (f : X → Y) where
  data : ∀ {L : ℕ → ℕ} {x : Rows X}, Data L x → Data L (fun n i ↦ f (x n i))
  growth : PositiveBound fun k ↦ ∀ x : X, code (f x) + 2 ≤ (code x + 2)^k

namespace Update

@[expose] public noncomputable def self (X : Type) [Format X] : Update (fun x : X ↦ x) :=
  ⟨fun h ↦ h,1,by decide,fun _ ↦ by simp⟩

@[expose] public noncomputable def const (y : Y) : Update (fun _ : X ↦ y) := by
  refine ⟨fun h ↦ Data.const h.len y,code y+2,by omega,fun x ↦ ?_⟩
  exact (Nat.lt_two_pow_self (n := code y+2)).le.trans
    (Nat.pow_le_pow_left (by omega) _)

@[expose] public noncomputable def comp {f : X → Y} {g : Y → Z} (b : Update g) (a : Update f) :
    Update (fun x ↦ g (f x)) := by
  obtain ⟨j,p,u⟩ := a.growth
  obtain ⟨k,l,v⟩ := b.growth
  refine ⟨fun h ↦ b.data (a.data h),j*k,Nat.mul_pos p l,fun x ↦ ?_⟩
  rw [pow_mul]
  exact (v _).trans (Nat.pow_le_pow_left (u x) _)

@[expose] public noncomputable def first : Update (fun x : X × Y ↦ x.1) := by
  refine ⟨fun h ↦ h.fst,1,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [pow_one,code_pair]
  exact Nat.add_le_add_right (Nat.left_le_pair _ _) _

@[expose] public noncomputable def last : Update (fun x : X × Y ↦ x.2) := by
  refine ⟨fun h ↦ h.snd,1,by decide,?_⟩
  rintro ⟨x,y⟩
  rw [pow_one,code_pair]
  exact Nat.add_le_add_right (Nat.right_le_pair _ _) _

@[expose] public noncomputable def fst {f : Z → X × Y} (a : Update f) : Update (fun z ↦ (f z).1) :=
  first.comp a

@[expose] public noncomputable def snd {f : Z → X × Y} (a : Update f) : Update (fun z ↦ (f z).2) :=
  last.comp a

@[expose] public noncomputable def pair {f : X → Y} {g : X → Z} (a : Update f) (b : Update g) :
    Update (fun x ↦ (f x,g x)) := by
  obtain ⟨j,p,u⟩ := a.growth
  obtain ⟨k,l,v⟩ := b.growth
  refine ⟨fun h ↦ (a.data h).pair (b.data h),Max.max j k*2,by omega,fun x ↦ ?_⟩
  rw [pow_mul,code_pair]
  have r : Max.max (code (f x)) (code (g x)) + 2 ≤ (code x+2) ^ Max.max j k := by
    rw [← max_add_add_right]
    exact max_le ((u x).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      ((v x).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have t (u v : ℕ) (l : v < (u+1)^2) : v+2 ≤ (u+2)^2 := by
    rw [show (u+2)^2 = (u+1)^2+2*u+3 by ring]
    omega
  exact (t _ _ (Nat.pair_lt_max_add_one_sq _ _)).trans (Nat.pow_le_pow_left r 2)

@[expose] public noncomputable def plus : Update (fun x : ℕ × ℕ ↦ x.1 + x.2) := by
  refine ⟨fun h ↦ Data.of_nat (h.fst.nat.add h.snd.nat),2,by decide,?_⟩
  rintro ⟨x,y⟩
  simp only [code_pair,code_nat]
  nlinarith [Nat.left_le_pair x y,Nat.right_le_pair x y]

@[expose] public noncomputable def times : Update (fun x : ℕ × ℕ ↦ x.1 * x.2) := by
  refine ⟨fun h ↦ Data.of_nat (h.fst.nat.mul h.snd.nat),2,by decide,?_⟩
  rintro ⟨x,y⟩
  simp only [code_pair,code_nat]
  nlinarith [Nat.mul_le_mul (Nat.left_le_pair x y) (Nat.right_le_pair x y)]

@[expose] public noncomputable def add {f g : X → ℕ} (a : Update f) (b : Update g) : Update (fun x ↦ f x + g x) :=
  plus.comp (a.pair b)

@[expose] public noncomputable def mul {f g : X → ℕ} (a : Update f) (b : Update g) : Update (fun x ↦ f x * g x) :=
  times.comp (a.pair b)

variable {f : X → X} (a : Update f)
include a

@[expose] public noncomputable def transport :
    MapsRows (fun w ↦ code (f (decode X w))) := by
  intro L x k
  have u : Data L (fun n i ↦ decode X (x n i)) := k.congr (by intros; simp)
  exact (a.data u).pack

@[expose] public noncomputable def uniform :
    PositiveBound fun k ↦ ∀ j : ℕ, ∀ x, code (f^[j] x) + 2 ≤ (code x+2)^(k^j) := by
  obtain ⟨k,p,h⟩ := a.growth
  refine ⟨k,p,fun j x ↦ ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul,iterate_succ_apply']
    exact (h _).trans (Nat.pow_le_pow_left ih _)

@[expose] public noncomputable def run {L : ℕ → ℕ} {x : Rows X} {q : Rows ℕ} (u : Data L x) (v : Pack L q) :
    Data L (fun n i ↦ f^[q n i] (x n i)) := by
  let G := fun w ↦ code (f (decode X w))
  have d (j : ℕ) (x : X) : G^[j] (code x) = code (f^[j] x) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',ih]; simp [G]
  obtain ⟨k,p,g⟩ := a.uniform
  obtain ⟨U,r,_,b⟩ := u.pack.cap
  obtain ⟨V,t,_,m⟩ := v.cap
  have K := (r.add (.const 2)).pow ((Term.const k).pow t)
  have l (n) (i) (hi : i < L n) (j) (hj : j < q n i+1) :
      G^[j] (code (x n i)) < (U n+2)^(k^V n) := by
    rw [d]
    have h := (g j (x n i)).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (b n i hi).le 2) _)
    have z := m n i hi
    exact (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans_le (h.trans
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right p (by omega))))
  exact (Pack.steps a.transport u.pack v K (by intro; positivity) l).congr fun _ _ _ ↦ d _ _

end Update

end MandelbrotArea.ArithmeticTerm
