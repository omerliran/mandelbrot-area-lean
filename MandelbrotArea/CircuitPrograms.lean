module

public import MandelbrotArea.CircuitPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Compiling a finite arithmetic expression

The size is computed independently of the input. The two registers
used by binary composition are uniquely determined by the input.
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

open Value (var const)

public structure Op (f : ℕ → ℕ → ℕ) where
  size : ℕ
  test : ∀ {α : Type} {x y z : (α → ℕ) → ℕ}, Value x → Value y → Value z →
    Test (fun u ↦ z u = f (x u) (y u))
  count : ∀ {α : Type} {x y z : (α → ℕ) → ℕ} (a : Value x) (b : Value y) (c : Value z),
    (test a b c).size = size

@[expose] public def plus : Op (·+·) :=
  ⟨0,fun a b c ↦ c.eq (a.add b),fun _ _ _ ↦ rfl⟩

@[expose] public def times : Op (·*·) :=
  ⟨0,fun a b c ↦ c.eq (a.mul b),fun _ _ _ ↦ rfl⟩

@[expose] public def minus : Op (·-·) := ⟨1,@subtract,@count_subtract⟩

@[expose] public def quotient : Op (·/·) := ⟨4,@divide,@count_divide⟩

@[expose] public def exponent : Op (fun a b ↦ a^b) := ⟨65,@power,@count_power⟩

public structure Program (f : ℕ → ℕ) where
  size : ℕ
  test : ∀ {α : Type} {x y : (α → ℕ) → ℕ}, Value x → Value y →
    Test (fun u ↦ y u = f (x u))
  count : ∀ {α : Type} {x y : (α → ℕ) → ℕ} (a : Value x) (b : Value y),
    (test a b).size = size

namespace Program

variable {α : Type} {x y : (α → ℕ) → ℕ}
variable {f g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}

@[expose] public def input : Program (fun n ↦ n) := ⟨0,fun a b ↦ b.eq a,fun _ _ ↦ rfl⟩

@[expose] public def constant (k : ℕ) : Program (fun _ ↦ k) :=
  ⟨0,fun _ b ↦ b.eq (.const k),fun _ _ ↦ rfl⟩

@[expose] public def binary (p : Program f) (q : Program g) (r : Op h)
    (a : Value x) (b : Value y) : Test (fun u ↦ y u = h (f (x u)) (g (x u))) := by
  let i := a.lift (Sum.inl : α → α ⊕ Fin 2)
  let w (j : Fin 2) := var (Sum.inr j : α ⊕ Fin 2)
  let l := (p.test i (w 0)).and ((q.test i (w 1)).and (r.test (w 0) (w 1) (b.lift Sum.inl)))
  refine (l.hide ?_).congr ?_
  · intro z u v d e
    funext j
    fin_cases j
    · exact d.1.trans e.1.symm
    · exact d.2.1.trans e.2.1.symm
  · intro z
    change (∃ u : Fin 2 → ℕ, u 0=f (x z) ∧ u 1=g (x z) ∧ y z=h (u 0) (u 1)) ↔ _
    constructor
    · rintro ⟨u,s,t,v⟩
      rwa [s,t] at v
    · exact fun v ↦ ⟨![f (x z),g (x z)],rfl,rfl,v⟩

public theorem binary_count (p : Program f) (q : Program g) (r : Op h)
    (a : Value x) (b : Value y) : (binary p q r a b).size = 2+(p.size+(q.size+r.size)) := by
  simp only [binary,size_congr,size_hide,size_and,Program.count,Op.count]

@[expose] public def combine (p : Program f) (q : Program g) (r : Op h) :
    Program (fun n ↦ h (f n) (g n)) :=
  ⟨2+(p.size+(q.size+r.size)),binary p q r,binary_count p q r⟩

open ArithmeticTerm

@[expose] public def compile (t : Formula f) : Program f := by
  induction t with
  | input => exact input
  | const k => exact constant k
  | add _ _ p q => exact p.combine q plus
  | sub _ _ p q => exact p.combine q minus
  | mul _ _ p q => exact p.combine q times
  | div _ _ p q => exact p.combine q quotient
  | pow _ _ p q => exact p.combine q exponent

end Program

end
end MandelbrotArea.Circuit
