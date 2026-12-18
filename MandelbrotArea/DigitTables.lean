module

public import MandelbrotArea.DigitFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Simultaneous products and sums without variable-length arithmetic

The product uses opposing strides modulo a repunit, leaving the
diagonal in the low digits. For sums the first remainder transposes
a rectangle with two spare positions, and the second adds the rows.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

namespace word

variable {B L D : ℕ} {f g : ℕ → ℕ}

private lemma position {r T : ℕ} (a : r = L+1) (b : T = r*r+1) :
    ∃ z : ℕ → ℕ → ℕ, ∀ i < L, ∀ j < L,
      z i j < T ∧ r*i+(T+1-r)*j ≡ z i j [MOD T] ∧
      (if i = j then z i j = i else L ≤ z i j) := by
  have lo : r ≤ T := by nlinarith
  refine ⟨fun i j ↦ if j ≤ i then r*i+j-r*j else T+r*i+j-r*j,?_⟩
  intro i hi j hj
  have w : r*i+j < T := by nlinarith [Nat.mul_le_mul_left r (show i+1 ≤ L from hi)]
  have v : r*j < T := by nlinarith [Nat.mul_le_mul_left r hj.le]
  have x : (T+1-r)*j+r*j = T*j+j := by
    rw [← add_mul,Nat.sub_add_cancel (by omega)]
    ring
  dsimp only
  by_cases l : j ≤ i
  · rw [ite_eq_left l]
    have k := Nat.mul_le_mul_left r l
    refine ⟨by omega,?_,?_⟩
    · rw [show r*i+(T+1-r)*j = r*i+j-r*j+T*j by omega]
      simp
    · split
      next e => subst i; omega
      next e =>
        have z := Nat.mul_le_mul_left r (show j+1 ≤ i by omega)
        rw [mul_add,mul_one] at z
        omega
  · rw [ite_eq_right l,ite_eq_right (show i ≠ j by omega)]
    have k := Nat.mul_le_mul_left r (show i+1 ≤ j by omega)
    have g := Nat.mul_le_mul_left r (show j+1 ≤ r by omega)
    rw [mul_add,mul_one] at k g
    refine ⟨by omega,?_,by omega⟩
    have y : r*i+(T+1-r)*j+T = T+r*i+j-r*j+T*j := by omega
    calc
      _ ≡ r*i+(T+1-r)*j+T [MOD T] := by simp
      _ = _ := y
      _ ≡ _ [MOD T] := by simp

public theorem multiply
    (b : (∑ i ∈ range L, ∑ j ∈ range L, f i * g j) + 1 < B)
    {r T : ℕ} (a : r = L+1) (c : T = r*r+1) :
    ((word (B^r) L f * word (B^(T+1-r)) L g) % (B^T-1)) % B^L =
      word B L (fun i ↦ f i * g i) := by
  obtain ⟨z,h⟩ := position a c
  have v : word (B^r) L f * word (B^(T+1-r)) L g =
      ∑ i ∈ range L, ∑ j ∈ range L, f i * g j * B^(r*i+(T+1-r)*j) := by
    rw [word,word,sum_mul]
    refine sum_congr rfl (fun i _ ↦ ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun j _ ↦ ?_)
    rw [← pow_mul,← pow_mul,pow_add]
    ring
  rw [v,matrix_fold (z := fun i j ↦ r*i+(T+1-r)*j) (v := z) (by omega) b
    (fun i hi j hj ↦ (h i hi j hj).1) (fun i hi j hj ↦ (h i hi j hj).2.1)]
  apply low
  · apply fold_sum
    intro i hi
    have e : (∑ j ∈ range L, if i=j then f i*g j*B^i else 0) = f i*g i*B^i := by
      simp [hi]
    rw [← e]
    apply fold_sum
    intro j hj
    have m := (h i hi j hj).2.2
    by_cases a : i = j
    · rw [ite_eq_left a] at m ⊢
      rw [m]
    · rw [ite_eq_right a] at m ⊢
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow B m) _)
  · apply bound
    intro i hi
    have k := single_le_sum (f := fun j ↦ f i * g j) (fun _ _ ↦ Nat.zero_le _)
      (mem_range.mpr hi)
    have t := single_le_sum (f := fun i ↦ ∑ j ∈ range L, f i * g j) (fun _ _ ↦ Nat.zero_le _)
      (mem_range.mpr hi)
    omega

public theorem group (x : ℕ → ℕ → ℕ)
    (d : 0 < D) (b : (∑ i ∈ range L, ∑ j ∈ range D, x i j) + 1 < B)
    {r T : ℕ} (a : r = L+2) (c : T = r*D-1) :
    (word (B^r) (L*D) (fun k ↦ x (k/D) (k%D)) % (B^T-1)) % (B^r-1) =
      word B L (fun i ↦ ∑ j ∈ range D, x i j) := by
  have p : 2 ≤ r*D := by nlinarith
  have e (i : ℕ) (hi : i < L) (j : ℕ) (hj : j < D) : i+r*j < T := by
    have m := Nat.mul_le_mul_left r (show j+1 ≤ D from hj)
    rw [mul_add,mul_one] at m
    omega
  have s (i j : ℕ) : r*(i*D+j) ≡ i+r*j [MOD T] := by
    have v : r*D ≡ 1 [MOD T] := by rw [c]; exact Nat.modEq_sub (by omega)
    rw [show r*(i*D+j) = r*D*i+r*j by ring]
    simpa using (v.mul_right i).add_right (r*j)
  have t (i j : ℕ) : i+r*j ≡ i [MOD r] := by
    simp
  rw [rows x d]
  simp only [← pow_mul]
  rw [matrix_fold (z := fun i j ↦ r*(i*D+j)) (v := fun i j ↦ i+r*j)
      (by omega) b e (fun i _ j _ ↦ s i j),
    matrix_fold (z := fun i j ↦ i+r*j) (v := fun i _ ↦ i)
      (by omega) b (fun i hi _ _ ↦ by omega) (fun i _ j _ ↦ t i j)]
  simp only [word,sum_mul]

end word

end MandelbrotArea.ArithmeticTerm
