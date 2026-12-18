module

public import MandelbrotArea.PackedTables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# Comparisons, selection, and sums over a rectangle

A test is represented by a packed row of zeros and ones. The proof
uses arithmetic on those rows, without any test in the term language.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

open scoped Classical

@[expose] public noncomputable def truth (p : Prop) : ℕ := if p then 1 else 0

@[simp] public lemma truth_true {p : Prop} (q : p) : truth p = 1 := by simp [truth,q]
@[simp] public lemma truth_false {p : Prop} (q : ¬p) : truth p = 0 := by simp [truth,q]

@[expose] public def Test (L : ℕ → ℕ) (p : Rows Prop) :=
  Pack L (fun n i ↦ truth (p n i))

variable {L D : ℕ → ℕ} {x y : Rows ℕ} {p q : Rows Prop}

namespace Test

@[expose] public noncomputable def pack (a : Test L p) : Pack L (fun n i ↦ truth (p n i)) := a

@[expose] public noncomputable def len (a : Test L p) : Term L := a.pack.len

@[expose] public noncomputable def congr (h : Test L p) (a : ∀ n i, i < L n → (p n i ↔ q n i)) : Test L q :=
  h.pack.congr (fun n i b ↦ congrArg truth (propext (a n i b)))

@[expose] public noncomputable def neg (a : Test L p) : Test L (fun n i ↦ ¬p n i) := by
  apply ((Pack.const a.len 1).sub a.pack).congr
  intro n i _
  by_cases h : p n i <;> simp [h]

@[expose] public noncomputable def and (a : Test L p) (b : Test L q) : Test L (fun n i ↦ p n i ∧ q n i) := by
  apply (a.pack.mul b.pack).congr
  intro n i _
  by_cases h : p n i <;> simp [h]

@[expose] public noncomputable def or (a : Test L p) (b : Test L q) : Test L (fun n i ↦ p n i ∨ q n i) :=
  (a.neg.and b.neg).neg.congr (by intros; tauto)

@[expose] public noncomputable def select (a : Test L p) (h : Pack L x) (k : Pack L y)
    [∀ n i, Decidable (p n i)] : Pack L (fun n i ↦ if p n i then x n i else y n i) := by
  apply ((a.pack.mul h).add (a.neg.pack.mul k)).congr
  intro n i _
  by_cases g : p n i <;> simp [g]

@[expose] public noncomputable def guard (a : Test L p) (h : Pack L x) [∀ n i, Decidable (p n i)] :
    Pack L (fun n i ↦ if p n i then x n i else 0) := a.select h (Pack.const h.len _)

@[expose] public noncomputable def duplicate (a : Test L p) (d : Term D) (h : ∀ n, 0 < D n) :
    Test (fun n ↦ L n * D n) (expand D p) := a.pack.duplicate d h

end Test

namespace Pack

@[expose] public noncomputable def isZero (h : Pack L x) : Test L (fun n i ↦ x n i = 0) := by
  apply ((const h.len 1).sub h).congr
  intro n i _
  unfold truth
  split <;> omega

@[expose] public noncomputable def le (a : Pack L x) (b : Pack L y) : Test L (fun n i ↦ x n i ≤ y n i) :=
  (a.sub b).isZero.congr (fun _ _ _ ↦ Nat.sub_eq_zero_iff_le)

@[expose] public noncomputable def lt (a : Pack L x) (b : Pack L y) : Test L (fun n i ↦ x n i < y n i) :=
  (b.le a).neg.congr (fun _ _ _ ↦ not_le)

@[expose] public noncomputable def eq (a : Pack L x) (b : Pack L y) : Test L (fun n i ↦ x n i = y n i) :=
  ((a.le b).and (b.le a)).congr (fun _ _ _ ↦ le_antisymm_iff.symm)

@[expose] public noncomputable def max (a : Pack L x) (b : Pack L y) : Pack L (fun n i ↦ Max.max (x n i) (y n i)) :=
  ((a.sub b).add b).congr (by intros; omega)

@[expose] public noncomputable def square (a : Pack L x) : Pack L (fun n i ↦ x n i ^ 2) :=
  (a.mul a).congr (fun _ _ _ ↦ (sq _).symm)

@[expose] public noncomputable def rect (l : Term L) (d : Term D) (a : ∀ n, 0 < D n)
    (f : ℕ → ℕ → ℕ → ℕ)
    (t : Pack (fun n ↦ L n * D n) (fun n i ↦ f n (i/D n) (i%D n))) :
    Pack L (fun n i ↦ ∑ j ∈ range (D n), f n i j) := by
  apply (t.total d a l).congr
  intro n i _
  apply sum_congr rfl
  intro j hj
  rw [mul_comm i (D n),Nat.mul_add_div (a n),Nat.div_eq_of_lt (mem_range.mp hj),add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hj)]

public structure Cap (L : ℕ → ℕ) (x : Rows ℕ) where
  D : ℕ → ℕ
  program : Term D
  pos : ∀ n, 0 < D n
  bound : ∀ n i, i < L n → x n i < D n

@[expose] public noncomputable def cap (a : Pack L x) : Cap L x := by
  obtain ⟨U,u,k,_⟩ := a.spec
  exact ⟨_,u.add (.const 1),fun _ ↦ Nat.succ_pos _,fun n i hi ↦ (k _ _ hi).trans (Nat.lt_succ_self _)⟩

end Pack

end MandelbrotArea.ArithmeticTerm
