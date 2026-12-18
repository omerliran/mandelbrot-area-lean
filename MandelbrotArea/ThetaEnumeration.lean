module

public import MandelbrotArea.ThetaEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Enumerating every rejected assignment exactly once

At a given level the digit width is determined by the linear
factor. A specialized table can be interpreted using just arithmetic
on a bounded range.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm (digit word truth)
open Circuit.Test (first)

variable {D B j n : ℕ}

@[expose] public def point (D B j : ℕ) (i : Fin D) := digit B j i.val

public lemma unique_digits (p : 0 < B) :
    Set.InjOn (point D B) (Finset.range (B^D)) := by
  intro i hi j hj h
  have a := word.recover p (Finset.mem_range.mp hi)
  have b := word.recover p (Finset.mem_range.mp hj)
  exact a.symm.trans ((word.congr (fun k l ↦ congrFun h ⟨k,l⟩)).trans b)

public lemma digits_exist (p : 0 < B) (x : Fin D → ℕ) (u : ∀ i, x i < B) :
    ∃ j ∈ Finset.range (B^D), point D B j = x := by
  let y (k : ℕ) := if h : k < D then x ⟨k,h⟩ else 0
  have e (i : Fin D) : y i.val = x i := dite_eq_left i.isLt
  have m (k) (h : k < D) : y k < B := (e ⟨k,h⟩).trans_lt (u _)
  refine ⟨word B D y,Finset.mem_range.mpr (word.bound m),funext fun i ↦ ?_⟩
  exact (word.read p m i.val i.isLt).trans (e i)

@[expose] public def offset (D : ℕ) (x : ℕ → ℕ) :=
  3 + D * ∑ i ∈ Finset.range D, x i

public lemma offset_eq (D : ℕ) (x : ℕ → ℕ) :
    offset D x = scale (fun i : Fin D ↦ x i.val) := by
  rw [offset,scale,Fin.sum_univ_eq_sum_range]

@[expose] public def bad (s n : ℕ) (x : ℕ → ℕ) :=
  run s x ≠ 0 ∧ x 0 + offset (dim s) x * run s x = n

@[expose] public def misses (s n : ℕ) :=
  ∑ j ∈ Finset.range (side (dim s) n ^ dim s), truth (bad s n (digit (side (dim s) n) j))

public theorem misses_bound (s n : ℕ) : misses s n ≤ 2^(n-3) := by
  refine le_trans ?_ (side_bound (dim s) n)
  apply le_trans (b:= ∑ _j ∈ Finset.range (side (dim s) n ^ dim s), (1:ℕ))
  · apply Finset.sum_le_sum
    intro j _
    unfold truth
    split <;> decide
  · simp

public lemma bad_bound (s n : ℕ) (x : ℕ → ℕ) (h : bad s n x) : 3 ≤ n := by
  have e := Nat.le_mul_of_pos_right (offset (dim s) x) (Nat.pos_of_ne_zero h.1)
  have t := h.2
  unfold offset at e t
  omega

public theorem misses_zero (s : ℕ) (h : n < 3) : misses s n = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ArithmeticTerm.truth_false ?_
  exact fun k ↦ h.not_ge (bad_bound s n _ k)

@[expose] public def Template.Reject (t : Template) (n : ℕ) (x : Fin (2+t.m) → ℕ) :=
  ¬ t.Accept t.seed x ∧ t.level t.seed x = n

public lemma Template.bad_seed (t : Template) (n : ℕ) (x : ℕ → ℕ) :
    bad t.seed n x ↔ t.Reject n (fun i ↦ x i.val) := by
  rw [bad,t.dim_seed,t.run_seed,offset_eq,Reject,Accept,level]
  simp only [ne_eq,energy_zero]
  rfl

public lemma Template.box (t : Template) (n : ℕ) (x : Fin (2+t.m) → ℕ)
    (h : t.Reject n x) : ∃ j ∈ Finset.range (side (2+t.m) n ^ (2+t.m)),
      point (2+t.m) (side (2+t.m) n) j = x :=
  digits_exist (Nat.succ_pos _) x (fits ((t.fail _ _ h.1).trans_eq h.2)).2

public lemma Template.enumerate (t : Template) (n : ℕ) :
    misses t.seed n =
    ∑ j ∈ Finset.range (side (2+t.m) n ^ (2+t.m)),
      truth (t.Reject n (point (2+t.m) (side (2+t.m) n) j)) := by
  rw [misses,t.dim_seed]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg truth (propext (t.bad_seed n _))

end
end MandelbrotArea.LatticeTheta
