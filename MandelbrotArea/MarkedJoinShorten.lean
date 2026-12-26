module

public import MandelbrotArea.MarkedJoinBasic

/-!
# Shortening walks at selected vertices

A run can pass through any number of new vertices. A run from one old
vertex to another consumes at least two steps and contributes at most
one step to the shortened walk.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

universe u

variable {α : Type u}

/-- A walk with its exact number of edges. -/
public inductive Steps (R : α → α → Prop) (a : α) : ℕ → α → Prop
  | refl : Steps R a 0 a
  | next {n : ℕ} {b c : α} : Steps R a n b → R b c → Steps R a (n+1) c

/-- A nonempty walk whose internal vertices are outside the old set. -/
public inductive Steps.Run (R : α → α → Prop) (O : Set α) : α → α → Prop
  | single {a b : α} : R a b → Steps.Run R O a b
  | join {a b c : α} : Steps.Run R O a b → Steps.Run R O b c → b ∉ O → Steps.Run R O a c

variable {R S : α → α → Prop} {a b : α} {O : Set α} {n : ℕ}

/-- Only a run between different old vertices needs an edge in the
shortened walk. While the endpoint is outside the old set, record its
last visit and reserve one step for the unfinished run. -/
public theorem Steps.shorten (h : Steps R a n b) (i : a ∈ O) (j : b ∈ O)
    (v : ∀ ⦃a b⦄, a ∈ O → b ∈ O → ¬ R a b)
    (w : ∀ ⦃a b⦄, a ∈ O → b ∈ O → a ≠ b → Steps.Run R O a b → S a b) :
    ∃ l, 2*l ≤ n ∧ Steps S a l b := by
  suffices ∃ l, (b ∈ O ∧ 2*l ≤ n ∧ Steps S a l b) ∨
      (b ∉ O ∧ 2*l+1 ≤ n ∧ ∃ d ∈ O, Steps S a l d ∧ Steps.Run R O d b) by
    obtain ⟨l,⟨_,k,s⟩|⟨e,_⟩⟩ := this
    · exact ⟨l,k,s⟩
    exact (e j).elim
  clear j
  induction h with
  | refl => exact ⟨0,Or.inl ⟨i,le_rfl,.refl⟩⟩
  | @next n b c _ edge ih =>
    obtain ⟨l,⟨old,k,s⟩|⟨outside,k,d,old,s,run⟩⟩ := ih
    · exact ⟨l,Or.inr ⟨fun e ↦ v old e edge,Nat.succ_le_succ k,b,old,s,.single edge⟩⟩
    have last := run.join (.single edge) outside
    by_cases finish : c ∈ O
    · rcases eq_or_ne d c with rfl|ne
      · exact ⟨l,Or.inl ⟨finish,by omega,s⟩⟩
      exact ⟨l+1,Or.inl ⟨finish,by omega,s.next (w old finish ne last)⟩⟩
    exact ⟨l,Or.inr ⟨finish,k.trans (Nat.le_succ n),d,old,s,last⟩⟩

end MandelbrotArea.Periods.Renorm.Coverage.Windows
