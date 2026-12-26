module

public import MandelbrotArea.ForcedCrossingGroups
public import MandelbrotArea.ForcedCrossingWalk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Select distinct steps even for walks with repetitions
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {A : Type*} {R T : A → A → Prop} {f : A → A} {x y a b c z u v : A} {n l : ℕ}

variable {V : Finset A} {E : A → Set A}

/-- On an indexed walk we can select one traversed edge in each group.
The selected *positions* are distinct, even on a walk that revisits
vertices. -/
public theorem Crossings.positions (h : Crossings R a z f V E) (w : ℕ → A)
    (u : w 0 = a) (v : w n = z) (p : ∀ i < n, R (w i) (w (i+1))) :
    ∃ g : A → ℕ, InjOn g (V : Set A) ∧
      ∀ x ∈ V, g x < n ∧ w (g x) = x ∧ w (g x + 1) ∈ E x := by
  have d := traversed.steps w n
  rw [u,v] at d
  have b (x : A) : ∃ i : ℕ, x ∈ V → i < n ∧ w i = x ∧ w (i+1) ∈ E x := by
    by_cases k : x ∈ V
    · obtain ⟨y,e,j,a',l,rfl⟩ := h.hit (traversed.sub p) d x k
      exact ⟨j,fun _ => ⟨a',l,e⟩⟩
    exact ⟨0,fun s => (k s).elim⟩
  choose g t using b
  refine ⟨g,?_,t⟩
  exact fun x i y j e => (t x i).2.1.symm.trans ((congrArg w e).trans (t y j).2.1)

/-- Finitely many labels imply finitely many exits per group,
without any bound on the size of the lifted graph. -/
public theorem Crossings.finite (h : Crossings R a z f V E) (v : x ∈ V)
    {M : Set A} (b : M.Finite) (e : ∀ ⦃x y⦄, R x y → f y ∈ M) : (E x).Finite :=
  Set.Finite.of_injOn (fun _ i => e (h.edges x v _ i).1) (h.inject x v) b

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
