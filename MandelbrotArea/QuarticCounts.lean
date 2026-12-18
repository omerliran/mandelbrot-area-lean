module

public import MandelbrotArea.QuarticRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact lattice multiplicities including failures

At level n the arithmetic count of failed assignments is subtracted from
the quota. The input to the test is the description of the test itself.
There is no recursive call to the counting procedure.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

variable {X Y : Fin D → ℕ} {l : List (Gate (Option (Fin D)))} {t : Template}

variable {z' : Fin (size D) → ℕ} {f : ℕ → ℕ} {d : ℕ → ℕ → ℕ}

@[expose] public def bad (s n : ℕ) (x : ℕ → ℕ) :=
  compute (dim s) s x ≠ 0 ∧ x 0 + weight (dim s) * compute (dim s) s x = n

@[expose] public def missed (s n : ℕ) :=
  ∑ j ∈ Finset.range (radix (dim s) n ^ size (dim s)),
    truth (bad s n (digit (radix (dim s) n) j))

public lemma missed_bound (s n : ℕ) : missed s n ≤ 2^(n-3) := by
  refine le_trans ?_ (radix_bound (dim s) n)
  apply le_trans (b:= ∑ _j ∈ Finset.range (radix (dim s) n ^ size (dim s)), (1:ℕ))
  · apply Finset.sum_le_sum
    intro j _
    unfold truth
    split <;> decide
  · simp

public lemma missed_zero (s : ℕ) (l : n < 3) : missed s n = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ArithmeticTerm.truth_false ?_
  rintro ⟨e,u⟩
  exact l.not_ge (fits (Nat.pos_of_ne_zero e) (Nat.le_add_left _ _ |>.trans_eq u)).1

@[expose] public def level (t : Template) (z : Fin (size (2+t.m)) → ℕ) :=
  left z (first (0:Fin 2)) + weight (2+t.m) * residual t.seed t.tests z

@[expose] public def reject (t : Template) (n : ℕ) (z : Fin (size (2+t.m)) → ℕ) :=
  residual t.seed t.tests z ≠ 0 ∧ level t z = n

public lemma bad_seed (t : Template) (x : ℕ → ℕ) :
    bad t.seed n x ↔ reject t n (digits (2+t.m) x) := by
  rw [bad,read_seed,t.dim_seed,reject,level]
  rfl

public theorem rejected (t : Template) (n : ℕ) : Counts (reject t n) (missed t.seed n) := by
  classical
  let D := 2+t.m
  let b := radix D n
  let l := Finset.range (b^size D)
  let w := point (size D) b
  let g := l.filter fun i ↦ reject t n (w i)
  have p : 0 < b := radix_pos D n
  refine ⟨g.image w,fun x ↦ ?_,?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨j,e,rfl⟩
      exact (Finset.mem_filter.mp e).2
    · rintro ⟨e,u⟩
      have f := bounded (n:=n) e ((Nat.le_add_left _ _).trans_eq u)
      obtain ⟨j,v,rfl⟩ := digits_exist p x f
      exact ⟨j,Finset.mem_filter.mpr ⟨v,e,u⟩,rfl⟩
  · have a : Set.InjOn w g := (unique_digits p).mono (Finset.filter_subset _ _)
    have d : missed t.seed n = ∑ j ∈ l, truth (reject t n (w j)) := by
      rw [missed,t.dim_seed]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg truth (propext (bad_seed _ _))
    rw [Finset.card_image_of_injOn a,d]
    simp only [truth,Finset.sum_boole,Nat.cast_id]
    rfl

@[expose] public def pass (t : Template) (n : ℕ) (z : Fin (size (2+t.m)) → ℕ) :=
  residual t.seed t.tests z = 0 ∧ level t z = n

public theorem passed (h : t.Spec d) (n : ℕ) : Counts (pass t n) (d t.seed n) := by
  classical
  obtain ⟨l,a,b⟩ := h.passed n
  have i : Injective (lift (D:=2+t.m)) :=
    fun _ _ e ↦ by simpa using congrArg left e
  refine ⟨l.image lift,fun x ↦ ?_,by rw [Finset.card_image_of_injective _ i,b]⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,e,rfl⟩
    obtain ⟨v,g⟩ := (a y).mp e
    have u := lift_ok (show valid (put t.seed y) t.tests from v)
    rw [t.pass _ _ v] at g
    exact ⟨u,by rw [level,u,left_lift,mul_zero,add_zero,g]⟩
  rintro ⟨v,k⟩
  have e := lift_iff.mp v
  refine ⟨left x,(a _).mpr ⟨e.1,?_⟩,e.2⟩
  rw [level,v,mul_zero,add_zero] at k
  exact (t.pass _ _ e.1).trans k

public theorem count_level (h : t.Spec d) (n : ℕ) :
    Counts (fun z ↦ level t z = n) (d t.seed n + missed t.seed n) := by
  classical
  obtain ⟨l,a,b⟩ := passed h n
  obtain ⟨r,u,v⟩ := rejected t n
  have e : Disjoint l r := Finset.disjoint_left.mpr fun x i j ↦
    ((u x).mp j).1 ((a x).mp i).1
  refine ⟨l ∪ r,fun x ↦ ?_,by rw [Finset.card_union_of_disjoint e,b,v]⟩
  rw [Finset.mem_union,a,u,pass,reject]
  by_cases z : residual t.seed t.tests x = 0 <;> simp [z]

end
end MandelbrotArea.LatticeTheta.Quartic
