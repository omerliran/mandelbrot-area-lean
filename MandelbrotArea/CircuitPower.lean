module

public import MandelbrotArea.CircuitTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A polynomial circuit for unrestricted natural powers

One indicator selects the two small bases, the second selects
zero exponent. The raised base is always at least two.
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

open Value (var const)

@[expose] public def Power (b n c : ℕ) (w : Fin 3 → ℕ) :=
  w 0 * w 0 = w 0 ∧ w 0 * (b*b) = w 0 * b ∧ Flag n (w 1) ∧
    (2 ≤ b+2*w 0 ∧ w 2 = (b+2*w 0)^n) ∧
    c+w 0*(w 2+b*w 1) = w 2+w 0*(b+w 1)

@[expose] public def powerVars (b n : ℕ) : Fin 3 → ℕ :=
  let m := if b < 2 then 1 else 0
  ![m,if n=0 then 1 else 0,(b+2*m)^n]

public lemma small_bit (b s : ℕ) :
    (s*s=s ∧ s*(b*b)=s*b ∧ 2 ≤ b+2*s) ↔ s = if b<2 then 1 else 0 := by
  rw [bit_iff]
  by_cases p : b<2
  · rw [ite_eq_left p]
    rcases (by omega : b=0 ∨ b=1) with a|a <;> subst b <;> simp <;> omega
  · rw [ite_eq_right p]
    have k : b*b ≠ b := fun h ↦ p (by have := (bit_iff b).mp h; omega)
    constructor
    · rintro ⟨l|l,t,_⟩
      · exact l
      · simp [l,k] at t
    · rintro rfl; simp; omega

public lemma pow_correct (b n c : ℕ) (w : Fin 3 → ℕ) :
    Power b n c w ↔ c=b^n ∧ w=powerVars b n := by
  have e : w=powerVars b n ↔ w 0 = (if b<2 then 1 else 0) ∧
      w 1 = (if n=0 then 1 else 0) ∧ w 2=(b+2*w 0)^n := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨p,q,t⟩
      funext j
      fin_cases j
      · exact p
      · exact q
      · rw [p] at t; exact t
  have o : (w 0*w 0 = w 0 ∧ w 0*(b*b)=w 0*b ∧ Flag n (w 1) ∧
      (2 ≤ b+2*w 0 ∧ w 2=(b+2*w 0)^n)) ↔ w=powerVars b n := by
    rw [e,← small_bit,flag_iff]; tauto
  have p : Power b n c w ↔ w=powerVars b n ∧
      c+w 0*(w 2+b*w 1) = w 2+w 0*(b+w 1) := by rw [Power,← o]; tauto
  rw [p]
  conv_rhs => rw [and_comm]
  refine and_congr_right fun h ↦ ?_
  rw [h]
  by_cases u : b<2
  · rcases (by omega : b=0 ∨ b=1) with a|a
    · subst b
      rcases n.eq_zero_or_pos with g|g
      · simp [powerVars,g]
      · simp [powerVars,g.ne',Nat.zero_pow g]
    · subst b
      simp [powerVars]; omega
  · simp [powerVars,u]

public theorem pow_unique (b n c : ℕ) (u v : Fin 3 → ℕ)
    (p : Power b n c u) (q : Power b n c v) : u=v :=
  ((pow_correct _ _ _ _).mp p).2.trans ((pow_correct _ _ _ _).mp q).2.symm

variable {α : Type} {x y z : (α → ℕ) → ℕ}

@[expose] public def power (a : Value x) (m : Value y) (d : Value z) :
    Test (fun u ↦ z u = x u ^ y u) := by
  let w (i : Fin 3) := var (Sum.inr i : α ⊕ Fin 3)
  let b := a.lift (Sum.inl : α → α ⊕ Fin 3)
  let n := m.lift (Sum.inl : α → α ⊕ Fin 3)
  let c := d.lift (Sum.inl : α → α ⊕ Fin 3)
  let i := ((w 0).mul (w 0)).eq (w 0)
  let j := ((w 0).mul (b.mul b)).eq ((w 0).mul b)
  let l := exponential (b.add ((const 2).mul (w 0))) n (w 2)
  let h := (c.add ((w 0).mul ((w 2).add (b.mul (w 1))))).eq
    ((w 2).add ((w 0).mul (b.add (w 1))))
  let t := i.and (j.and ((n.flag (w 1)).and (l.and h)))
  refine (t.hide (fun u v w h k ↦ pow_unique (x u) (y u) (z u) v w h k)).congr ?_
  intro u
  change (∃ w, Power (x u) (y u) (z u) w) ↔ _
  simp [pow_correct]

@[simp] public theorem size_and {R S : (α → ℕ) → Prop} (p : Test R) (q : Test S) :
    (p.and q).size = p.size+q.size := rfl

@[simp] public theorem size_congr {R S : (α → ℕ) → Prop} (p : Test R) (f : ∀ x, R x ↔ S x) :
    (p.congr f).size = p.size := rfl

@[simp] public theorem size_eq (p : Value x) (q : Value y) : (p.eq q).size = 0 := rfl

@[simp] public theorem size_flag (p : Value x) (q : Value y) : (p.flag q).size = 1 := rfl

@[simp] public theorem size_hide {m : ℕ} {R : (α ⊕ Fin m → ℕ) → Prop} (p : Test R)
    (f : ∀ x u v, R (Sum.elim x u) → R (Sum.elim x v) → u=v) :
    (p.hide f).size = m+p.size := rfl

@[simp] public theorem size_lt (p : Value x) (q : Value y) : (p.lt q).size = 1 := rfl

public theorem count_power (a : Value x) (b : Value y) (c : Value z) :
    (power a b c).size = 65 := by
  unfold power
  dsimp only
  rw [size_congr,size_hide]
  simp only [size_and,size_eq,size_flag,count_exponential]

end
end MandelbrotArea.Circuit
