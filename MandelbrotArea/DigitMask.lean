module

public import MandelbrotArea.StraightLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Independent truncated subtraction

An extra leading bit in each field prevents borrowing. Mask that bit
to recover the comparison and then mask the lower bits only in the
fields where the subtraction was valid.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

namespace word

variable {L s : ℕ} {f g : ℕ → ℕ}

private lemma by_bits (x y s : ℕ) :
    x &&& y = (x%2^s &&& y%2^s) + 2^s * (x/2^s &&& y/2^s) := by
  rw [← Nat.and_mod_two_pow,← Nat.and_div_two_pow,Nat.mod_add_div]

public lemma logical (a : ∀ i < L, f i < 2^s) (b : ∀ i < L, g i < 2^s) :
    word (2^s) L f &&& word (2^s) L g = word (2^s) L (fun i ↦ f i &&& g i) := by
  induction L generalizing f g with
  | zero => simp
  | succ L ih =>
    have e := ih (f := fun i ↦ f (i+1)) (g := fun i ↦ g (i+1))
      (fun i hi ↦ a _ (by omega)) (fun i hi ↦ b _ (by omega))
    have l := a 0 (by omega)
    have k := b 0 (by omega)
    rw [split,split,split]
    rw [by_bits _ _ s]
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt k,Nat.div_eq_of_lt l,Nat.div_eq_of_lt k,
      zero_add,zero_add,e,mul_comm (2^s)]

private lemma high {x : ℕ} (a : x < 2*2^s) :
    x &&& 2^s = 2^s * (x / 2^s) := by
  have p := Nat.two_pow_pos s
  have e : x/2^s < 2 := (Nat.div_lt_iff_lt_mul p).mpr a
  have h : x/2^s &&& 1 = x/2^s := by
    rcases (show x/2^s = 0 ∨ x/2^s = 1 by exact (by omega : ∀ i : ℕ, i < 2 → i = 0 ∨ i = 1) _ e) with l|l <;> simp [l]
  rw [by_bits _ _ s]
  rw [Nat.mod_self,Nat.and_zero,zero_add,Nat.div_self p,h]

private lemma low_part {x y : ℕ} (a : x < 2^s) (b : y < 2^s) :
    (2^s+x-y) &&& ((2^s-1)*((2^s+x-y)/2^s)) = x-y := by
  rcases le_or_gt y x with e|e
  · rw [Nat.add_sub_assoc e,add_comm (2^s),Nat.add_div_right _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (show x-y < 2^s by omega),zero_add,mul_one,
      Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.div_eq_of_lt (show 2^s+x-y < 2^s by omega),mul_zero,Nat.and_zero,Nat.sub_eq_zero_of_le e.le]

public theorem cut (a : ∀ i < L, f i < 2^s) (b : ∀ i < L, g i < 2^s) :
    let P := word (2^(s+1)) L (fun _ ↦ 2^s)
    let Z := P + word (2^(s+1)) L f - word (2^(s+1)) L g
    Z &&& ((2^s-1)*((Z &&& P)/2^s)) = word (2^(s+1)) L (fun i ↦ f i - g i) := by
  let z := fun i ↦ 2^s + f i - g i
  let c := fun i ↦ z i / 2^s
  have p := Nat.two_pow_pos s
  have k (i) (hi : i < L) : z i < 2^(s+1) := by
    rw [pow_succ]
    unfold z
    have := a i hi
    omega
  have e : (word (2^(s+1)) L z &&& word (2^(s+1)) L (fun _ ↦ 2^s)) =
      2^s * word (2^(s+1)) L c := by
    rw [logical k (fun _ _ ↦ Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)),scale]
    exact congr fun i hi ↦ high (by rw [← pow_succ']; exact k i hi)
  have u (i) (hi : i < L) : (2^s-1)*c i < 2^(s+1) := by
    have d : c i < 2 := (Nat.div_lt_iff_lt_mul p).mpr (by rw [← pow_succ']; exact k i hi)
    have l := Nat.mul_le_mul_left (2^s-1) (show c i ≤ 1 by omega)
    rw [pow_succ]
    omega
  dsimp only
  rw [add,sub (fun i hi ↦ (b i hi).le.trans (Nat.le_add_right _ _))]
  change word (2^(s+1)) L z &&& ((2^s-1)*
    ((word (2^(s+1)) L z &&& word (2^(s+1)) L (fun _ ↦ 2^s))/2^s)) = _
  rw [e,Nat.mul_div_cancel_left _ p,scale,logical k u]
  exact congr fun i hi ↦ low_part (a i hi) (b i hi)

end word

end MandelbrotArea.ArithmeticTerm
