module

public import MandelbrotArea.RowUpdate
public import MandelbrotArea.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact rational arithmetic without reduction

Use triples of natural numbers for an unreduced signed rational.
The denominator is one plus the third coordinate. Both arithmetic
operations below are polynomial in the coordinates.
-/

open Finset Function

namespace MandelbrotArea.ArithmeticTerm

public abbrev Fr := ℕ × ℕ × ℕ

namespace Fr

@[expose] public def value (x : Fr) : ℚ := ((x.1:ℚ)-x.2.1)/(x.2.2+1:ℚ)

@[expose] public def nat (n : ℕ) : Fr := (n,0,0)

@[expose] public def neg (x : Fr) : Fr := (x.2.1,x.1,x.2.2)

@[expose] public def den (x y : Fr) := x.2.2*y.2.2 + x.2.2 + y.2.2

@[expose] public def add (x y : Fr) : Fr :=
  (x.1*(y.2.2+1) + y.1*(x.2.2+1),x.2.1*(y.2.2+1) + y.2.1*(x.2.2+1),den x y)

@[expose] public def sub (x y : Fr) : Fr := add x (neg y)

@[expose] public def mul (x y : Fr) : Fr :=
  (x.1*y.1+x.2.1*y.2.1,x.1*y.2.1+x.2.1*y.1,den x y)

@[simp] public lemma num (n : ℕ) : value (nat n) = n := by simp [value,nat]

@[simp] public lemma minus (x : Fr) : value (neg x) = -value x := by
  simp only [value,neg]
  ring

private lemma denom (x y : Fr) : (den x y : ℚ)+1 = (x.2.2+1:ℚ)*(y.2.2+1:ℚ) := by
  unfold den; push_cast; ring

@[simp] public lemma plus (x y : Fr) : value (add x y) = value x + value y := by
  simp only [value,add,denom]
  push_cast
  field_simp
  ring

@[simp] public lemma diff (x y : Fr) : value (sub x y) = value x - value y := by
  rw [sub,plus,minus,sub_eq_add_neg]

@[simp] public lemma times (x y : Fr) : value (mul x y) = value x * value y := by
  simp only [value,mul,denom]
  push_cast
  field_simp
  ring

public lemma lt (x y : Fr) : value x < value y ↔ (sub x y).1 < (sub x y).2.1 := by
  rw [← sub_neg,← diff,value,div_lt_iff₀ (by positivity),zero_mul,sub_neg,Nat.cast_lt]

@[expose] public def dyadic (n : ℕ) : Fr := (1,0,2^n-1)

@[simp] public lemma dyadic_eq (n : ℕ) : value (dyadic n) = Periods.Grid.halfPower n := by
  simp only [value,dyadic,Periods.Grid.halfPower,div_pow,one_pow,Nat.cast_one,Nat.cast_zero,
    sub_zero,Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_pow]
  norm_num

end Fr

namespace Update

variable {X : Type} [Format X] {f g : X → Fr}

@[expose] public noncomputable def fneg (a : Update f) : Update (fun x ↦ Fr.neg (f x)) :=
  a.snd.fst.pair (a.fst.pair a.snd.snd)

@[expose] public noncomputable def fden (a : Update f) (b : Update g) : Update (fun x ↦ Fr.den (f x) (g x)) :=
  (((a.snd.snd.mul b.snd.snd).add a.snd.snd).add b.snd.snd)

@[expose] public noncomputable def fadd (a : Update f) (b : Update g) : Update (fun x ↦ Fr.add (f x) (g x)) := by
  have x := a.snd.snd.add (const 1)
  have y := b.snd.snd.add (const 1)
  exact ((a.fst.mul y).add (b.fst.mul x)).pair
    (((a.snd.fst.mul y).add (b.snd.fst.mul x)).pair (a.fden b))

@[expose] public noncomputable def fsub (a : Update f) (b : Update g) : Update (fun x ↦ Fr.sub (f x) (g x)) :=
  a.fadd b.fneg

@[expose] public noncomputable def fmul (a : Update f) (b : Update g) : Update (fun x ↦ Fr.mul (f x) (g x)) :=
  ((a.fst.mul b.fst).add (a.snd.fst.mul b.snd.fst)).pair
    (((a.fst.mul b.snd.fst).add (a.snd.fst.mul b.fst)).pair (a.fden b))

end Update

/-- A row of rational results can use different triples in each entry. -/
public structure Numeric (L : ℕ → ℕ) (x : Rows ℚ) where
  z : Rows Fr
  table : Data L z
  value : ∀ n i, Fr.value (z n i) = x n i

namespace Numeric

variable {L : ℕ → ℕ} {x y : Rows ℚ} {i : Rows ℕ}

@[expose] public noncomputable def len (a : Numeric L x) : Term L := by obtain ⟨_,k,_⟩ := a; exact k.len

@[expose] public noncomputable def const (l : Term L) (q : ℚ) : Numeric L (fun _ _ ↦ q) := by
  let c : Fr := (q.num.toNat,(-q.num).toNat,q.den-1)
  refine ⟨_,Data.const l c,fun _ _ ↦ ?_⟩
  have h : (↑q.num.toNat:ℚ)-↑(-q.num).toNat = ↑q.num := by
    exact_mod_cast (show (↑q.num.toNat:ℤ)-↑(-q.num).toNat = q.num by omega)
  simp only [c,Fr.value,h]
  rw [← Nat.cast_add_one,Nat.sub_add_cancel q.den_pos,Rat.num_div_den]

@[expose] public noncomputable def nat (h : Pack L i) : Numeric L (fun n j ↦ (i n j:ℚ)) :=
  ⟨fun n j ↦ Fr.nat (i n j),(Data.of_nat h).pair (Data.const h.len ((0:ℕ),(0:ℕ))),
    fun _ _ ↦ Fr.num _⟩

@[expose] public noncomputable def half (h : Pack L i) : Numeric L (fun n j ↦ Periods.Grid.halfPower (i n j)) :=
  ⟨fun n j ↦ Fr.dyadic (i n j),(Data.const h.len (1:ℕ)).pair ((Data.const h.len (0:ℕ)).pair
    (Data.of_nat ((h.pow 2).sub (Pack.const h.len 1)))),fun _ _ ↦ Fr.dyadic_eq _⟩

@[expose] public noncomputable def add (a : Numeric L x) (b : Numeric L y) :
    Numeric L (fun n j ↦ x n j + y n j) := by
  obtain ⟨u,h,e⟩ := a
  obtain ⟨v,k,g⟩ := b
  exact ⟨_,(Update.first.fadd Update.last).data (h.pair k),
    fun n j ↦ (Fr.plus (u n j) (v n j)).trans (by rw [e,g])⟩

@[expose] public noncomputable def sub (a : Numeric L x) (b : Numeric L y) :
    Numeric L (fun n j ↦ x n j - y n j) := by
  obtain ⟨u,h,e⟩ := a
  obtain ⟨v,k,g⟩ := b
  exact ⟨_,(Update.first.fsub Update.last).data (h.pair k),
    fun n j ↦ (Fr.diff (u n j) (v n j)).trans (by rw [e,g])⟩

@[expose] public noncomputable def mul (a : Numeric L x) (b : Numeric L y) :
    Numeric L (fun n j ↦ x n j * y n j) := by
  obtain ⟨u,h,e⟩ := a
  obtain ⟨v,k,g⟩ := b
  exact ⟨_,(Update.first.fmul Update.last).data (h.pair k),
    fun n j ↦ (Fr.times (u n j) (v n j)).trans (by rw [e,g])⟩

@[expose] public noncomputable def square (a : Numeric L x) : Numeric L (fun n j ↦ x n j ^ 2) := by
  simp only [sq]; exact a.mul a

@[expose] public noncomputable def div (a : Numeric L x) (c : ℚ) : Numeric L (fun n j ↦ x n j / c) := by
  simp only [div_eq_mul_inv]; exact a.mul (const a.len _)

@[expose] public noncomputable def lt (a : Numeric L x) (b : Numeric L y) : Test L (fun n j ↦ x n j < y n j) := by
  obtain ⟨u,h,e⟩ := a
  obtain ⟨v,k,g⟩ := b
  have t := (Update.first.fsub Update.last).data (h.pair k)
  exact (t.fst.nat.lt t.snd.fst.nat).congr fun n j _ ↦ by
    rw [← e,← g,Fr.lt]

end Numeric

end MandelbrotArea.ArithmeticTerm
