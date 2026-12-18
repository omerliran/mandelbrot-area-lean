module

public import MandelbrotArea.ThetaGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Joining two register graphs

Keep two calculations disjoint. Addition and multiplication each
introduce one further register. Equality is one more test with no
extra register.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


namespace Graph

open Circuit.Test (join first last joined join_first join_last)
open Atom (read)

variable {α : Type} {f g : (α → ℕ) → ℕ} {h : ℕ → ℕ → ℕ}

public structure Twin {α : Type} (f g : (α → ℕ) → ℕ) where
  size : ℕ
  tests : List (Gate (α ⊕ Fin size))
  left : Atom (α ⊕ Fin size)
  right : Atom (α ⊕ Fin size)
  values : (α → ℕ) → Fin size → ℕ
  spec : ∀ x y, valid (Sum.elim x y) tests ↔ y = values x
  lhs : ∀ x, read (Sum.elim x (values x)) left = f x
  rhs : ∀ x, read (Sum.elim x (values x)) right = g x

public lemma input_map {m n : ℕ} (x : α → ℕ) (y : Fin n → ℕ) (i : Fin m → Fin n) :
    Sum.elim x y ∘ Sum.map id i = Sum.elim x (y ∘ i) := by
  funext j
  cases j <;> rfl

@[expose] public def twin (p : Graph f) (q : Graph g) : Twin f g := by
  let l := Sum.map (id : α → α) (first (m:=p.size) (n:=q.size))
  let r := Sum.map (id : α → α) (last (m:=p.size) (n:=q.size))
  refine ⟨p.size+q.size,p.tests.map (Gate.map l) ++ q.tests.map (Gate.map r),
    Atom.map l p.output,Atom.map r q.output,fun x ↦ join (p.values x) (q.values x),?_,?_,?_⟩
  · intro x y
    unfold l r
    rw [valid_append,valid_map,valid_map,input_map,input_map,p.spec,q.spec]
    constructor
    · rintro ⟨u,v⟩
      apply joined (m:=p.size) (n:=q.size)
      · rwa [join_first]
      · rwa [join_last]
    · rintro rfl
      exact ⟨join_first _ _,join_last _ _⟩
  · intro x
    unfold l
    rw [Atom.read_map,input_map,join_first,p.result]
  · intro x
    unfold r
    rw [Atom.read_map,input_map,join_last,q.result]

@[expose] public def Twin.binary (p : Twin f g) (b : Binary h) :
    Graph (fun x ↦ h (f x) (g x)) := by
  let l := Sum.map (id : α → α) (first (m:=p.size) (n:=1))
  let w : Atom (α ⊕ Fin (p.size+1)) := .inl (.inr (last 0))
  let u := b.gate (Atom.map l p.left) (Atom.map l p.right) w
  refine ⟨p.size+1,u :: p.tests.map (Gate.map l),w,
    fun x ↦ join (p.values x) (fun _ ↦ h (f x) (g x)),?_,?_⟩
  · intro x y
    unfold u l
    rw [valid_cons,valid_map,input_map,p.spec,b.spec,Atom.read_map,Atom.read_map,input_map]
    change (y (last (0:Fin 1)) = _ ∧ _) ↔ _
    constructor
    · rintro ⟨k,m⟩
      rw [m,p.lhs,p.rhs] at k
      apply joined (m:=p.size) (n:=1)
      · rwa [join_first]
      · rw [join_last]
        funext i
        rw [Subsingleton.elim i 0]
        exact k
    · rintro rfl
      rw [join_first,p.lhs,p.rhs]
      exact ⟨congrFun (join_last _ _) 0,rfl⟩
  · intro x
    exact congrFun (join_last (p.values x) (fun _ : Fin 1 ↦ h (f x) (g x))) 0

@[expose] public def add (p : Graph f) (q : Graph g) : Graph (fun x ↦ f x + g x) :=
  (p.twin q).binary plus

@[expose] public def mul (p : Graph f) (q : Graph g) : Graph (fun x ↦ f x * g x) :=
  (p.twin q).binary times

@[expose] public def Twin.equal (p : Twin f g) : List (Gate (α ⊕ Fin p.size)) :=
  Gate.eq p.left p.right :: p.tests

public lemma Twin.valid_equal (p : Twin f g) (x : α → ℕ) (y : Fin p.size → ℕ) :
    valid (Sum.elim x y) p.equal ↔ f x = g x ∧ y = p.values x := by
  rw [equal,valid_cons,p.spec,Gate.ok_eq]
  by_cases m : y = p.values x
  · rw [m,p.lhs,p.rhs]
  · simp [m]

end Graph

end
end MandelbrotArea.LatticeTheta
