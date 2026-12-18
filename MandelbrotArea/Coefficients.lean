module

public import MandelbrotArea.Recurrence

/-! Compute each Taylor coefficient by finite rational arithmetic. One row
stores a positive degree, ordered by increasing cascade level. -/

open Finset

namespace MandelbrotArea

@[expose] public section

namespace Table

abbrev Rows := Array (List ℚ)

/-- A row omits the zero coefficients above its last level. -/
def entry (xs : List ℚ) (j : ℕ) : ℚ := xs[j]?.getD 0

/-- The constant term is 1 on every level. Row n holds degree n+1. -/
def read (t : Rows) (j : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => entry (t[n]?.getD []) j

/-- Compute degree n+1 from level j+depth-1 down to level j. -/
def row (t : Rows) (n j : ℕ) : ℕ → List ℚ
  | 0 => []
  | depth + 1 =>
    let above := row t n (j + 1) depth
    let cross := ∑ i ∈ range n, read t j (i + 1) * read t j (n - i)
    let extra := if shift j ≤ n + 1 then read t 0 (n + 1 - shift j) else 0
    ((entry above 0 - cross - extra) / 2) :: above

/-- Compute all degrees through N once. Only levels with 2^j ≤ n+1 are needed. -/
def build : ℕ → Rows
  | 0 => #[]
  | n + 1 =>
    let t := build n
    t.push (row t n 0 ((n + 1).log2 + 1))

theorem size_build (n : ℕ) : (build n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

/-- Correctness invariant for all computed rows, including the omitted zeros. -/
def Correct (t : Rows) (n : ℕ) : Prop :=
  ∀ j m, m ≤ n → (read t j m : ℂ) = a j m

private lemma row_correct {t : Rows} {n : ℕ} (h : Correct t n) (j depth : ℕ)
    (cut : n + 1 < 2 ^ (j + depth)) (i : ℕ) :
    (entry (row t n j depth) i : ℂ) = a (j + i) (n + 1) := by
  induction depth generalizing i j with
  | zero =>
    have hz : n + 1 < 2 ^ (j + i) :=
      lt_of_lt_of_le cut (Nat.pow_le_pow_right (by decide) (by omega))
    simp [row, entry, a_vanish hz]
  | succ depth ih =>
    have hu := ih (j + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc])
    cases i with
    | succ i =>
      simpa only [row, entry, List.getElem?_cons_succ, Nat.succ_add, Nat.add_succ] using hu i
    | zero =>
      have conv :
          ((∑ i ∈ range n, read t j (i + 1) * read t j (n - i) : ℚ) : ℂ) =
          ∑ i ∈ range n, a j (i + 1) * a j (n - i) := by
        rw [Rat.cast_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [Rat.cast_mul, h j _ (mem_range.mp hi), h j _ (Nat.sub_le n i)]
      have hs := shift_pos j
      have extra :
          ((if shift j ≤ n + 1 then read t 0 (n + 1 - shift j) else 0 : ℚ) : ℂ) =
          if shift j ≤ n + 1 then a 0 (n + 1 - shift j) else 0 := by
        split
        · exact h 0 _ (by omega)
        · exact Rat.cast_zero
      simp only [Nat.add_zero]
      rw [a_recurrence j n]
      simp only [row, entry, List.getElem?_cons_zero, Option.getD_some, Rat.cast_div, Rat.cast_sub,
        Rat.cast_ofNat, conv, extra]
      rw [← entry.eq_def, hu 0, Nat.add_zero]

theorem build_correct (n : ℕ) : Correct (build n) n := by
  induction n with
  | zero =>
    intro j m hm
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [read, a_constant]
  | succ n ih =>
    intro j m hm
    cases m with
    | zero => simp [read, a_constant]
    | succ m =>
      simp only [build, read, Array.getElem?_push, size_build]
      split
      · subst m
        simpa using row_correct ih 0 ((n + 1).log2 + 1) (by simpa using
          (Nat.lt_log2_self (n := n + 1))) j
      · exact ih j (m + 1) (by omega)

end Table

/-- Coefficient of w^(-n) in the exterior map, including its constant b₀. -/
def b (n : ℕ) : ℚ := Table.read (Table.build (n + 1)) 0 (n + 1)

theorem b_correct (n : ℕ) : (b n : ℂ) = bcoeff 2 n :=
  (Table.build_correct (n + 1) 0 (n + 1) le_rfl).trans (a_exterior n)

/-- The rational factor of π from the first N terms (indices 0 through N-1).
This computes a finite prefix, with no assertion about the size of its error. -/
def factor (N : ℕ) : ℚ :=
  let t := Table.build N
  1 - ∑ n ∈ range N, (n : ℚ) * Table.read t 0 (n + 1) ^ 2

theorem factor_eq (N : ℕ) : factor N = 1 - ∑ n ∈ range N, (n : ℚ) * b n ^ 2 := by
  dsimp only [factor]
  apply congrArg ((1 : ℚ) - ·)
  refine sum_congr rfl fun n hn ↦ ?_
  have h : Table.read (Table.build N) 0 (n + 1) = b n := by
    apply Rat.cast_injective (α := ℂ)
    rw [Table.build_correct N 0 _ (mem_range.mp hn), a_exterior, b_correct]
  rw [h]

end

end MandelbrotArea
