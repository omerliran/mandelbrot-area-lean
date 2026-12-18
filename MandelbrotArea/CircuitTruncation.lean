module

public import MandelbrotArea.CircuitPell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Truncation and division at every natural input

For subtraction the single witness is the complementary truncated
difference. A zero-test flag implements the total convention for division.
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

variable {α : Type} {x y z : (α → ℕ) → ℕ}

open Value (var const)

public lemma diff_correct (a b d r : ℕ) : (d+b=a+r ∧ d*r=0) ↔
    d = a-b ∧ r=b-a := by
  rw [Nat.mul_eq_zero]
  omega

@[expose] public def subtract (a : Value x) (b : Value y) (d : Value z) :
    Test (fun u ↦ z u = x u - y u) := by
  let r := var (Sum.inr 0 : α ⊕ Fin 1)
  let f := d.lift (Sum.inl : α → α ⊕ Fin 1)
  let k := (f.add (b.lift Sum.inl)).eq ((a.lift Sum.inl).add r)
  let p := k.and ((f.mul r).eq (.const 0))
  refine (p.one ?_).congr ?_
  · intro u m n t l
    exact ((diff_correct (x u) (y u) (z u) m).mp t).2.trans
      ((diff_correct (x u) (y u) (z u) n).mp l).2.symm
  · intro u
    change (∃ m, z u+y u=x u+m ∧ z u*m=0) ↔ _
    simp_rw [diff_correct]
    simp

@[expose] public def Flag (a k : ℕ) := a*k = 0 ∧ k*k=k ∧ 1 ≤ a+k

public lemma bit_iff (k : ℕ) : k*k=k ↔ k=0 ∨ k=1 := by
  constructor
  · intro v
    rcases k.eq_zero_or_pos with h|h
    · exact Or.inl h
    exact Or.inr (Nat.eq_of_mul_eq_mul_left h (by rw [mul_one]; exact v))
  · rintro (rfl|rfl) <;> decide

public lemma flag_iff (a k : ℕ) : Flag a k ↔ k = if a=0 then 1 else 0 := by
  rw [Flag,Nat.mul_eq_zero,bit_iff]
  split <;> omega

@[expose] public def Value.flag (a : Value x) (d : Value z) : Test (fun u ↦ Flag (x u) (z u)) :=
  ((a.mul d).eq (.const 0)).and (((d.mul d).eq d).and ((const 1).le (a.add d)))

@[expose] public def Divide (a b c : ℕ) (w : Fin 2 → ℕ) :=
  Flag b (w 0) ∧ w 1 < b+w 0 ∧ w 1 + (b+w 0)*c + (w 0)*a = a

public lemma divide_iff (a b c : ℕ) (w : Fin 2 → ℕ) :
    Divide a b c w ↔ c=a/b ∧ w= ![if b=0 then 1 else 0,if b=0 then 0 else a%b] := by
  have e (x y : ℕ) : w = ![x,y] ↔ w 0 = x ∧ w 1 = y :=
    ⟨fun h ↦ by rw [h]; exact ⟨rfl,rfl⟩,by
      rintro ⟨r,s⟩; funext i; fin_cases i; exact r; exact s⟩
  rw [Divide,flag_iff,e]
  by_cases p : b=0
  · subst b
    simp
    constructor
    · rintro ⟨r,s,t⟩
      rw [r] at s t
      simp at s t
      omega
    · rintro ⟨r,s,t⟩; simp [r,s,t]
  · have q := Nat.pos_of_ne_zero p
    simp only [ite_eq_right p]
    constructor
    · rintro ⟨r,s,t⟩
      simp [r] at s t
      have m := (Nat.div_mod_unique q).mpr ⟨t,s⟩
      exact ⟨m.1.symm,r,m.2.symm⟩
    · rintro ⟨r,s,t⟩
      simp [r,s,t,Nat.mod_lt _ q,Nat.mod_add_div]

public lemma two_unique (a b c : ℕ) (u v : Fin 2 → ℕ)
    (p : Divide a b c u) (q : Divide a b c v) : u=v :=
  ((divide_iff _ _ _ _).mp p).2.trans ((divide_iff _ _ _ _).mp q).2.symm

@[expose] public def divide (a : Value x) (b : Value y) (c : Value z) :
    Test (fun u ↦ z u = x u / y u) := by
  let w (i : Fin 2) := var (Sum.inr i : α ⊕ Fin 2)
  let k := b.lift (Sum.inl : α → α ⊕ Fin 2)
  let f := a.lift (Sum.inl : α → α ⊕ Fin 2)
  let r := k.add (w 0)
  let g := (w 1).add (r.mul (c.lift Sum.inl))
  let p := (k.flag (w 0)).and (((w 1).lt r).and ((g.add ((w 0).mul f)).eq f))
  refine (p.hide (fun u ↦ two_unique (x u) (y u) (z u))).congr ?_
  intro u
  change (∃ w, Divide (x u) (y u) (z u) w) ↔ _
  simp [divide_iff]

public theorem count_subtract (a : Value x) (b : Value y) (c : Value z) :
    (subtract a b c).size = 1 := rfl

public theorem count_divide (a : Value x) (b : Value y) (c : Value z) :
    (divide a b c).size = 4 := rfl

end
end MandelbrotArea.Circuit
