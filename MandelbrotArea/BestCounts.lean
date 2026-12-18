module

public import MandelbrotArea.RowCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Taking the best certified value so far

All counts are brought to a common denominator. A maximum is a
count of successful threshold tests bounded by the sum of its inputs.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

@[expose] public noncomputable def Pack.best {L : ℕ → ℕ} {x : Rows ℕ} (a : Pack L x) (f : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ (D E : ℕ → ℕ), Term D → Term E → (∀ n, 0 < D n) → (∀ n, 0 < E n) →
      Pack (fun n ↦ L n*D n*E n) (fun n i ↦ f n (i/E n/D n) (i%E n))) :
    Pack L (fun n i ↦ (range (x n i)).sup (f n i)) := by
  let M := fun n i ↦ (range (x n i)).sup (f n i)
  let g := fun n i t ↦ truth (t < M n i)
  have u := a.sum f (fun E z y ↦ by
    simpa using h (fun _ ↦ 1) E (Term.const 1) z (fun _ ↦ by decide) y)
  have e : ∀ D : ℕ → ℕ, Term D → (∀ n, 0 < D n) →
      Pack (fun n ↦ L n*D n) (fun n i ↦ g n (i/D n) (i%D n)) := by
    intro D d p
    have m := a.duplicate d p
    have j := columns d p a.len
    have w : Test (fun n ↦ L n * D n)
        (fun n i ↦ ∃ k < x n (i/D n), i%D n < f n (i/D n) k) := by
      apply Test.any m
      intro E z y
      exact (j.duplicate z y).lt (h D E d z p y)
    exact w.pack.congr fun n i _ ↦ congrArg truth (by simp [M])
  apply (u.sum g e).congr
  intro n i _
  exact count_lt (Finset.sup_le fun j hj ↦ single_le_sum (f := f n i) (fun _ _ ↦ Nat.zero_le _) hj)

open Periods

@[expose] public def best (f : ℕ → ℕ) (n : ℕ) :=
  (range n).sup (fun j ↦ f j * 4^(n-j))

@[expose] public def extra (f : ℕ → ℕ) (n : ℕ) :=
  best f (n+1) - 4 * best f n

@[expose] public noncomputable def best_term {f : ℕ → ℕ} (h : MapsRows f) : Term (best f) := by
  have a := Pack.scalar (Term.const 1) Term.input
  have k : Pack (fun _ ↦ 1) (fun n _ ↦ best f n) := by
    apply a.best (fun n _ j ↦ f j * 4^(n-j))
    intro D E d e p q
    have m := a.duplicate d p
    have i := Pack.columns e q m.len
    exact (h i).mul (((m.duplicate e q).sub i).pow 4)
  exact k.single

@[expose] public noncomputable def extra_term {f : ℕ → ℕ} (h : MapsRows f) : Term (extra f) :=
  ((best_term h).comp (Term.input.add (Term.const 1))).sub ((Term.const 4).mul (best_term h))

@[expose] public def gainInside := extra (fun n ↦ (Grid.selected n).card)
@[expose] public def gainOutside := extra (fun n ↦ (Grid.escaped n).card)

@[expose] public noncomputable def gain_inside : Term gainInside :=
  extra_term (f := fun n ↦ (Grid.selected n).card) selected_rows

@[expose] public noncomputable def gain_outside : Term gainOutside :=
  extra_term (f := fun n ↦ (Grid.escaped n).card) escaped_rows

@[simp] public lemma best_zero (f : ℕ → ℕ) : best f 0 = 0 := by simp [best]

public lemma best_step (f : ℕ → ℕ) (n : ℕ) : 4 * best f n ≤ best f (n+1) := by
  rcases n.eq_zero_or_pos with rfl|p
  · simp
  obtain ⟨j,k,e⟩ := (range n).exists_mem_eq_sup (nonempty_range_iff.mpr p.ne')
    (fun j ↦ f j * 4^(n-j))
  have l := mem_range.mp k
  rw [best,e,show 4 * (f j * 4^(n-j)) = f j * 4^(n+1-j) by
    rw [show n+1-j=n-j+1 by omega,pow_succ]; ring]
  exact le_sup (f := fun j ↦ f j * 4^(n+1-j)) (mem_range.mpr (by omega : j < n+1))

end MandelbrotArea.ArithmeticTerm
