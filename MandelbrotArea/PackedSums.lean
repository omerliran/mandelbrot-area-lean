module

public import MandelbrotArea.PackedTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bounded quantifiers and variable indices

A rectangle may be longer than the row requested by a given entry.
A comparison suppresses all unused entries. This also gives floor
division and variable powers of a common base.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

open scoped Classical

variable {L A : ℕ → ℕ} {x y : Rows ℕ}

public lemma shorten {k m : ℕ} (l : k ≤ m) (f : ℕ → ℕ) :
    (∑ j ∈ range m, if j < k then f j else 0) = ∑ j ∈ range k, f j := by
  have h := sum_subset (f := fun j ↦ if j < k then f j else 0) (range_mono l)
    (fun j _ b ↦ ite_eq_right (not_imp_not.mpr mem_range.mpr b))
  rw [← h]
  exact sum_congr rfl fun _ z ↦ ite_eq_left (mem_range.mp z)

public lemma count_lt {k m : ℕ} (l : k ≤ m) :
    (∑ j ∈ range m, truth (j < k)) = k := by
  refine Eq.trans ?_ ((shorten l (fun _ ↦ 1)).trans (by simp))
  exact sum_congr rfl fun j _ ↦ by by_cases u : j < k <;> simp [u]

namespace Pack

@[expose] public noncomputable def sum (a : Pack L x) (f : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ D : ℕ → ℕ, Term D → (∀ n, 0 < D n) →
      Pack (fun n ↦ L n*D n) (fun n i ↦ f n (i/D n) (i%D n))) :
    Pack L (fun n i ↦ ∑ j ∈ range (x n i), f n i j) := by
  obtain ⟨D,d,p,k⟩ := a.cap
  have v := ((columns d p a.len).lt (a.duplicate d p)).guard (h D d p)
  exact (rect a.len d p (fun n i j ↦ if j < x n i then f n i j else 0) v).congr
    fun n i hi ↦ shorten (k _ _ hi).le _

@[expose] public noncomputable def div (a : Pack L x) (b : Pack L y) : Pack L (fun n i ↦ x n i / y n i) := by
  let f := fun n i j ↦ truth (0 < y n i ∧ (j+1)*y n i ≤ x n i)
  have d : Pack L (fun n i ↦ ∑ j ∈ range (x n i), f n i j) := by
    apply a.sum
    intro D k p
    have t := a.len.mul k
    have Y := b.duplicate k p
    exact (((const t 0).lt Y).and
      ((((columns k p a.len).add (const t 1)).mul Y).le (a.duplicate k p))).pack
  apply d.congr
  intro n i _
  by_cases u : y n i = 0
  · simp [f,u]
  have p := Nat.pos_of_ne_zero u
  have e (j) : f n i j = truth (j < x n i / y n i) := by
    simp [f,p,← Nat.le_div_iff_mul_le p,Nat.succ_le_iff]
  simp_rw [e]
  exact count_lt (Nat.div_le_self _ _)

@[expose] public noncomputable def mod (a : Pack L x) (b : Pack L y) : Pack L (fun n i ↦ x n i % y n i) :=
  (a.sub (b.mul (a.div b))).congr fun _ _ _ ↦ (Nat.mod_def _ _).symm

@[expose] public noncomputable def power (a : Pack L x) (u : Term A) :
    Pack L (fun n i ↦ A n ^ x n i) := by
  obtain ⟨D,d,p,k⟩ := a.cap
  have g := ((columns d p a.len).eq (a.duplicate d p)).guard (tile d p a.len (powers d p u))
  apply (rect a.len d p (fun n i j ↦ if j = x n i then A n ^ j else 0) g).congr
  intro n i hi
  rw [sum_ite_eq',ite_eq_left (mem_range.mpr (k _ _ hi))]

@[expose] public noncomputable def pow (a : Pack L x) (base : ℕ) : Pack L (fun n i ↦ base ^ x n i) :=
  a.power (Term.const base)

end Pack

namespace Test

@[expose] public noncomputable def all (a : Pack L x) (f : ℕ → ℕ → ℕ → Prop)
    (h : ∀ D : ℕ → ℕ, Term D → (∀ n, 0 < D n) →
      Test (fun n ↦ L n*D n) (fun n i ↦ f n (i/D n) (i%D n))) :
    Test L (fun n i ↦ ∀ j < x n i, f n i j) := by
  have v := a.sum (fun n i j ↦ truth (¬f n i j)) (fun D d p ↦ (h D d p).neg.pack)
  apply v.isZero.congr
  intro n i _
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp [truth]

@[expose] public noncomputable def any (a : Pack L x) (f : ℕ → ℕ → ℕ → Prop)
    (h : ∀ D : ℕ → ℕ, Term D → (∀ n, 0 < D n) →
      Test (fun n ↦ L n*D n) (fun n i ↦ f n (i/D n) (i%D n))) :
    Test L (fun n i ↦ ∃ j < x n i, f n i j) := by
  have v := all a (fun n i j ↦ ¬f n i j) (fun D d p ↦ (h D d p).neg)
  apply v.neg.congr
  intro n i _
  simp

end Test

end MandelbrotArea.ArithmeticTerm
