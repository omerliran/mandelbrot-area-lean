module

public import MandelbrotArea.PackedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Realizing arrays of variable size

Repeat a coordinate over a new rectangular index, tabulate that index
and its powers, and then contract the index by summation. All bounds
are arithmetic expressions in the original input.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

variable {L D A : ℕ → ℕ} {x : Rows ℕ}

@[expose] public def expand {X : Type} (D : ℕ → ℕ) (x : Rows X) : Rows X :=
  fun n k ↦ x n (k / D n)

@[expose] public def column (D : ℕ → ℕ) : Rows ℕ := fun n k ↦ k % D n

namespace Pack

variable (d : Term D) (p : ∀ n, 0 < D n)
include d p

@[expose] public noncomputable def duplicate (h : Pack L x) : Pack (fun n ↦ L n * D n) (expand D x) := by
  obtain ⟨U,u,k,s⟩ := h.spec
  refine ⟨h.len.mul d,_,u.add (.const 2),?_,?_⟩
  · intro n i hi
    exact (k n _ ((Nat.div_lt_iff_lt_mul (p n)).mpr hi)).trans_le (Nat.le_add_right _ _)
  intro b c a
  have z (n) : U n ≤ 2^(b n*D n) := (show U n ≤ 2^b n by have := a n; omega).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (p n)))
  have f := d.uniform ((Term.const 2).pow c) (fun n ↦ by have := a n; omega) (Term.const 1)
  apply ((s _ (c.mul d) z).mul f).congr
  intro n
  rw [pow_mul,word.bundle _ _ _ (p n)]
  simp only [mul_one]
  rfl

@[expose] public noncomputable def tile (l : Term L) (h : Pack D x) :
    Pack (fun n ↦ L n * D n) (fun n j ↦ x n (column D n j)) := by
  obtain ⟨U,u,k,s⟩ := h.spec
  refine ⟨l.mul d,_,u.add (.const 2),fun n i _ ↦
    (k n _ (Nat.mod_lt _ (p n))).trans_le (Nat.le_add_right _ _),?_⟩
  intro b c a
  have f := l.uniform (((Term.const 2).pow c).pow d) (fun n ↦
    one_lt_pow₀ (by have := a n; omega) (p n).ne') (Term.const 1)
  apply (f.mul (s b c (fun n ↦ by have := a n; omega))).congr
  intro n
  rw [word.bundle _ _ _ (p n)]
  simp [column]

@[expose] public noncomputable def columns (l : Term L) : Pack (fun n ↦ L n * D n) (column D) :=
  tile d p l (index d)

@[expose] public noncomputable def total (l : Term L) (h : Pack (fun n ↦ L n * D n) x) :
    Pack L (fun n i ↦ ∑ j ∈ range (D n), x n (i*D n+j)) := by
  obtain ⟨U,u,k,s⟩ := h.spec
  let r := fun n ↦ L n+2
  have a : Term r := l.add (.const 2)
  have v := (((l.mul (d.mul u)).add u).add (d.mul u)).add (.const 2)
  have w (n i : ℕ) (hi : i < L n) :
      (∑ j ∈ range (D n), x n (i*D n+j)) ≤ D n * U n := by
    refine (sum_le_sum (g := fun _ ↦ U n) ?_).trans_eq (by simp)
    intro j hj
    have b := Nat.mul_le_mul_right (D n) (show i+1 ≤ L n from hi)
    rw [Nat.succ_mul] at b
    exact (k _ _ (by have := mem_range.mp hj; omega)).le
  refine ⟨l,_,v,fun n i hi ↦ by have := w n i hi; omega,?_⟩
  intro b c g
  have m (n) : U n ≤ 2^(b n*r n) := (show U n ≤ 2^b n by have := g n; omega).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by unfold r; omega)))
  have C := (Term.const 2).pow c
  have T := (a.mul d).sub (.const 1)
  apply (((s _ (c.mul a) m).mod ((C.pow T).sub (.const 1))).mod
    ((C.pow a).sub (.const 1))).congr
  intro n
  have e : (∑ i ∈ range (L n), ∑ j ∈ range (D n), x n (i*D n+j)) + 1 < 2^b n := by
    have f := sum_le_sum (s := range (L n)) (g := fun _ ↦ D n * U n)
      fun i hi ↦ w n i (mem_range.mp hi)
    simp at f
    have := g n
    omega
  have eq := word.group (fun i j ↦ x n (i*D n+j)) (p n) e (r := r n) rfl rfl
  simp only [Nat.div_add_mod'] at eq
  rw [pow_mul 2 (b n) (r n)]
  exact eq

@[expose] public noncomputable def powers (a : Term A) : Pack D (fun n j ↦ A n ^ j) := by
  have z := (((a.add (.const 1)).pow d).add (.const 2))
  refine ⟨d,_,z,?_,?_⟩
  · intro n i hi
    have u := (Nat.pow_le_pow_left (Nat.le_succ (A n)) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hi.le)
    exact lt_of_le_of_lt u (Nat.lt_add_of_pos_right (by decide))
  intro b c g
  have M := (Term.const 2).pow c
  have k (n) : 1 < 2^b n := by have := g n; omega
  let W := fun n ↦ A n * 2^b n
  have q : Term W := a.mul M
  let f := fun n ↦ ((W n ^ D n - 1)/(W n - 1)) + 1/(A n+1)
  have e : Term f := (((q.pow d).sub (.const 1)).div (q.sub (.const 1))).add
    ((Term.const 1).div (a.add (.const 1)))
  apply e.congr
  intro n
  have t : word (2^b n) (D n) (fun j ↦ A n ^ j) =
      word (W n) (D n) (fun _ ↦ 1) := by
    simp [word,W,mul_pow]
  rw [t]
  unfold f
  by_cases y : A n = 0
  · cases h : D n with
    | zero => have := p n; omega
    | succ j =>
      rw [word.split]
      simp only [W,y,zero_mul,mul_zero,add_zero]
      simp
  · have j : 1 < W n := (k n).trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero y))
    rw [word.geo j,Nat.div_eq_of_lt (by omega : 1 < A n+1),add_zero]


end Pack

end MandelbrotArea.ArithmeticTerm
