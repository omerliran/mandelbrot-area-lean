module

public import MandelbrotArea.CompiledSlots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite list of quadratic tests

Each test has the form a + b = c d for variables or natural constants.
Extra registers in a graph have one possible assignment for every input.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


variable {α β : Type}

/-- A register or an immediate natural number. -/
public abbrev Atom (α : Type) := α ⊕ ℕ

namespace Atom

@[expose] public def read (x : α → ℕ) (a : Atom α) : ℕ := Sum.elim x id a

@[expose] public def map (i : α → β) (a : Atom α) : Atom β := Sum.map i id a

public lemma read_map (x : β → ℕ) (i : α → β) (a : Atom α) :
    read x (map i a) = read (x ∘ i) a := by cases a <;> rfl

end Atom

public structure Gate (α : Type) where
  a : Atom α
  b : Atom α
  c : Atom α
  d : Atom α

namespace Gate

open Atom (read)

@[expose] public def ok (x : α → ℕ) (g : Gate α) : Prop :=
  read x g.a + read x g.b = read x g.c * read x g.d

@[expose] public def map (i : α → β) (g : Gate α) : Gate β :=
  ⟨Atom.map i g.a,Atom.map i g.b,Atom.map i g.c,Atom.map i g.d⟩

public lemma ok_map (x : β → ℕ) (i : α → β) (g : Gate α) :
    ok x (map i g) ↔ ok (x ∘ i) g := by simp only [ok,map,Atom.read_map]

@[expose] public def eq (u v : Atom α) : Gate α := ⟨u,.inr 0,v,.inr 1⟩

public lemma ok_eq (x : α → ℕ) (u v : Atom α) :
    ok x (eq u v) ↔ read x u = read x v := by
  change read x u + 0 = read x v * 1 ↔ _
  simp

end Gate

@[expose] public def valid (x : α → ℕ) (l : List (Gate α)) := ∀ g ∈ l, Gate.ok x g

public lemma valid_map (x : β → ℕ) (i : α → β) (l : List (Gate α)) :
    valid x (l.map (Gate.map i)) ↔ valid (x ∘ i) l := by
  simp [valid,Gate.ok_map]

public lemma valid_append (x : α → ℕ) (l m : List (Gate α)) :
    valid x (l ++ m) ↔ valid x l ∧ valid x m := by
  simp [valid,or_imp,forall_and]

public lemma valid_cons (x : α → ℕ) (g : Gate α) (l : List (Gate α)) :
    valid x (g :: l) ↔ Gate.ok x g ∧ valid x l := by
  simp [valid,or_imp,forall_and]

/-- A graph includes the auxiliary values themselves, to avoid choice in composition. -/
public structure Graph {α : Type} (f : (α → ℕ) → ℕ) where
  size : ℕ
  tests : List (Gate (α ⊕ Fin size))
  output : Atom (α ⊕ Fin size)
  values : (α → ℕ) → Fin size → ℕ
  spec : ∀ x y, valid (Sum.elim x y) tests ↔ y = values x
  result : ∀ x, Atom.read (Sum.elim x (values x)) output = f x

namespace Graph

open Atom (read)

@[expose] public def direct (a : Atom α) : Graph (fun x ↦ read x a) :=
  ⟨0,[],Atom.map Sum.inl a,fun _ ↦ Fin.elim0,
    fun x y ↦ iff_of_true (by simp [valid]) (Subsingleton.elim _ _),
    fun _ ↦ by rw [Atom.read_map]; rfl⟩

@[expose] public def var (i : α) : Graph (fun x ↦ x i) := direct (.inl i)
@[expose] public def const (k : ℕ) : Graph (fun _ : α → ℕ ↦ k) := direct (.inr k)

public structure Binary (f : ℕ → ℕ → ℕ) where
  gate : ∀ {α : Type}, Atom α → Atom α → Atom α → Gate α
  spec : ∀ {α : Type} (x : α → ℕ) (a b c), Gate.ok x (gate a b c) ↔
    read x c = f (read x a) (read x b)

@[expose] public def plus : Binary (·+·) where
  gate a b c := ⟨a,b,c,.inr 1⟩
  spec x a b c := by
    change read x a + read x b = read x c * 1 ↔ _
    rw [mul_one,eq_comm]

@[expose] public def times : Binary (·*·) where
  gate a b c := ⟨c,.inr 0,a,b⟩
  spec _ _ _ _ := by rfl

end Graph

end
end MandelbrotArea.LatticeTheta
