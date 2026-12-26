module

public import MandelbrotArea.ForcedCrossingBasic

/-!
# Directed edges used by an indexed walk

The walk is still available with the same length after restricting
the ambient relation to its actual traversals.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A : Type*} {R T : A → A → Prop} {a z : A} {n : ℕ}

/-- A directed edge occurring in the first n steps of the walk. -/
@[expose] public def traversed (v : ℕ → A) (n : ℕ) (a b : A) : Prop :=
  ∃ i < n, v i = a ∧ v (i+1) = b

public theorem Steps.mono (h : Steps R a n z) (e : ∀ ⦃a b⦄, R a b → T a b) : Steps T a n z := by
  induction h with
  | refl => exact .refl
  | next _ edge ih => exact ih.next (e edge)

public theorem traversed.steps (v : ℕ → A) (n : ℕ) : Steps (traversed v n) (v 0) n (v n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine Steps.next (ih.mono ?_) ⟨n,Nat.lt_succ_self n,rfl,rfl⟩
    rintro a b ⟨i,p,u,w⟩
    exact ⟨i,Nat.lt_succ_of_lt p,u,w⟩

public theorem traversed.sub {v : ℕ → A} (h : ∀ i < n, R (v i) (v (i+1))) :
    ∀ ⦃a b⦄, traversed v n a b → R a b := by
  rintro _ _ ⟨i,p,rfl,rfl⟩
  exact h i p

end MandelbrotArea.Periods.Renorm.Coverage.Windows
