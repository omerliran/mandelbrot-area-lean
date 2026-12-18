module

public import MandelbrotArea.SquareTests
public import MandelbrotArea.SquareMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Summable bounds after eliminating mixed terms
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

open PolynomialGrid

variable {α : Type} [Fintype α] {f : (α → ℕ) → ℕ} {u : Input α}

public theorem size_eq (t : Tests f) (u : Input α) :
    size (diff t u) = S u * ∏ i, ((diff t u (.inr i)).natAbs+1) := by
  rw [size,Fintype.prod_sum_type,S,size]
  simp only [aux]

public lemma lower (t : Tests f) (u : Input α) : S u ≤ size (diff t u) := by
  rw [size_eq]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun _ _ ↦ Nat.succ_pos _))

public lemma good_size (t : Tests f) (p : Good u) :
    S u * size (t.diff (X u)) ≤ size (diff t u) := by
  rw [size_eq, size]
  refine Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun i _ ↦ ?_))
  rw [main t p]
  omega

public lemma good_weight (p : Good u) (i : α) :
    X u i + 1 ≤ (raw u i + 1) * S u := by
  have y := err_bounds u (.single i)
  rw [err,p.one] at y
  nlinarith [S_pos u,show X u i+1 ≤ raw u i + S u by omega]

@[expose] public def copies (α : Type) [Fintype α] (r : ℕ) :=
  r + 4*Fintype.card α + 3

public lemma good_denom (t : Tests f) (p : Good u) (i : α) (r : ℕ) :
    (X u i+1) * size (t.diff (X u)) ^ r * S u ^ 2 ≤
      (raw u i+1) * size (diff t u) ^ copies α r := by
  have e := Nat.pow_le_pow_left (lower t u) 2
  have s := show 1 ≤ S u^r from Nat.pow_pos (S_pos _)
  calc
    _ ≤ ((raw u i+1) * S u) * ((S u * size (t.diff (X u))) ^ r) * S u ^ 2 := by
      rw [mul_pow]
      gcongr
      · exact good_weight p i
      · exact Nat.le_mul_of_pos_left _ s
    _ ≤ ((raw u i+1)*size (diff t u)) * size (diff t u) ^ r * size (diff t u)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (lower t u))
        (Nat.pow_le_pow_left (good_size t p) r)) e
    _ = (raw u i+1) * size (diff t u) ^ (1+r+2) := by rw [pow_add,pow_add,pow_one]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (size_pos _) (by unfold copies; omega))

public lemma bad_denom (t : Tests f) (p : ¬Good u) (i : α) (r : ℕ) :
    (∏ j, (raw u j+1)^2) * S u ^ 2 ≤
      (raw u i+1) * size (diff t u) ^ copies α r := by
  have h := Finset.prod_le_prod (s:=Finset.univ) (fun j _ ↦ Nat.pow_le_pow_left (small p j) 2)
  rw [Finset.prod_const,Finset.card_univ,← pow_mul,← pow_mul] at h
  apply (Nat.mul_le_mul_right (S u ^ 2) h).trans
  rw [← pow_add]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact (Nat.pow_le_pow_left (lower t u) _).trans
    (Nat.pow_le_pow_right (size_pos _) (by unfold copies; omega))

end
end MandelbrotArea.Factors.Separated
