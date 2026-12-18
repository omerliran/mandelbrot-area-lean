module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite arithmetic expressions and rows of digits

There are no summation or iteration constructors. Power and natural
division act on unbounded integers. Binary conjunction is a temporary
primitive whose elimination can be handled separately.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

/-- A finite expression in one natural-number input. -/
public inductive Term : (ℕ → ℕ) → Type
  | input : Term (fun n ↦ n)
  | const (a : ℕ) : Term (fun _ ↦ a)
  | add {f g} : Term f → Term g → Term (fun n ↦ f n + g n)
  | sub {f g} : Term f → Term g → Term (fun n ↦ f n - g n)
  | mul {f g} : Term f → Term g → Term (fun n ↦ f n * g n)
  | div {f g} : Term f → Term g → Term (fun n ↦ f n / g n)
  | pow {f g} : Term f → Term g → Term (fun n ↦ f n ^ g n)
  | band {f g} : Term f → Term g → Term (fun n ↦ f n &&& g n)

namespace Term

variable {f g : ℕ → ℕ}

@[expose] public noncomputable def congr (h : Term f) (e : ∀ n, f n = g n) : Term g := funext e ▸ h

@[expose] public noncomputable def comp (h : Term f) (k : Term g) : Term (fun n ↦ f (g n)) := by
  induction h with
  | input => exact k
  | const a => exact .const _
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | mul _ _ i j => exact i.mul j
  | div _ _ i j => exact i.div j
  | pow _ _ i j => exact i.pow j
  | band _ _ i j => exact i.band j

@[expose] public noncomputable def mod (h : Term f) (k : Term g) : Term (fun n ↦ f n % g n) := by
  apply (h.sub (k.mul (h.div k))).congr
  intro n
  have u := Nat.mod_add_div (f n) (g n)
  omega

@[expose] public noncomputable def max (h : Term f) (k : Term g) : Term (fun n ↦ Max.max (f n) (g n)) :=
  ((h.sub k).add k).congr (by intro n; omega)

end Term

/-- The entries need not be digits for the algebraic identities. -/
@[expose] public def word (B L : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range L, f i * B^i

namespace word

variable {B L : ℕ} {f g : ℕ → ℕ}

public lemma congr (e : ∀ i < L, f i = g i) : word B L f = word B L g :=
  sum_congr rfl (fun i hi ↦ by rw [e i (mem_range.mp hi)])

@[simp] public lemma zero (B : ℕ) (f : ℕ → ℕ) : word B 0 f = 0 := by simp [word]

@[simp] public lemma unit (B : ℕ) (f : ℕ → ℕ) : word B 1 f = f 0 := by simp [word]

public lemma succ (B L : ℕ) (f : ℕ → ℕ) : word B (L+1) f = word B L f + f L * B^L :=
  sum_range_succ _ _

public lemma split (B L : ℕ) (f : ℕ → ℕ) :
    word B (L+1) f = f 0 + word B L (fun i ↦ f (i+1))*B := by
  simp only [word,sum_range_succ',pow_zero,mul_one,pow_succ,sum_mul,← mul_assoc]
  rw [add_comm]

public lemma add (B L : ℕ) (f g : ℕ → ℕ) :
    word B L f + word B L g = word B L (fun i ↦ f i + g i) := by
  simp only [word,add_mul,sum_add_distrib]

public lemma sub (h : ∀ i < L, g i ≤ f i) :
    word B L f - word B L g = word B L (fun i ↦ f i - g i) := by
  have e : word B L f = word B L (fun i ↦ f i - g i) + word B L g := by
    rw [add]
    exact congr fun i hi ↦ (Nat.sub_add_cancel (h i hi)).symm
  rw [e,Nat.add_sub_cancel]

public lemma scale (B L x : ℕ) (f : ℕ → ℕ) : x * word B L f = word B L (fun i ↦ x * f i) := by
  simp only [word,mul_sum,mul_assoc]

public lemma bound (h : ∀ i < L, f i < B) : word B L f < B^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have a := ih (fun i hi ↦ h i (by omega))
    have b := Nat.mul_le_mul_right (B^L) (show f L + 1 ≤ B from h L (by omega))
    rw [succ,pow_succ']
    rw [Nat.add_mul,one_mul] at b
    omega

public lemma geo (b : 1 < B) (L : ℕ) :
    word B L (fun _ ↦ 1) = (B^L-1)/(B-1) := by
  have a : word B L (fun _ ↦ 1) * (B-1) + 1 = B^L := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [succ,one_mul,add_mul,add_right_comm,ih,← mul_one_add, Nat.add_sub_of_le b.le,pow_succ]
  symm
  exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)

public lemma stair (b : 1 < B) (L : ℕ) :
    word B L id = (L*B^L - B*((B^L-1)/(B-1)))/(B-1) := by
  rw [← geo b]
  have a : word B L id * (B-1) + B * word B L (fun _ ↦ 1) = L*B^L := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [succ,succ,id_eq,one_mul,add_mul,mul_add,add_add_add_comm,ih,pow_succ]
      rw [← add_assoc,← mul_one_add,Nat.add_sub_of_le b.le]
      ring
  symm
  exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)

end word

end MandelbrotArea.ArithmeticTerm
