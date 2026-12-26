module

public import MandelbrotArea.ForcedCrossingExtend
public import MandelbrotArea.ForcedCrossingShort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Counting compulsory vertices by the minimum length
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {A : Type*} {R T : A → A → Prop} {f : A → A} {x y a b c z u v : A} {n l : ℕ}

/-- Every vertex of a shortest walk except its target is compulsory.
Discarding the last edge gives the induction without choosing an
enumeration of all the vertices. -/
public theorem MinimumSteps.compulsory (h : MinimumSteps R a n z)
    (r : ∀ ⦃a c⦄, R a c → R c a) (d : Diagonals R f) (w : Steps R a n z) :
    ∃ V : Finset A, V.card = n ∧ ∀ x ∈ V, Compulsory R a z x := by
  induction w with
  | refl => exact ⟨∅,Finset.card_empty,by simp⟩
  | @next n y z pre e ih =>
    obtain ⟨V,k,w⟩ := ih (h.prev e)
    have out : y ∉ V := fun q => (w y q).1 rfl
    refine ⟨insert y V,by rw [Finset.card_insert_of_notMem out,k],?_⟩
    intro x i
    rcases Finset.mem_insert.mp i with rfl|j
    · exact h.last r d pre e
    have c := w x j
    refine ⟨?_,fun l => c.2 (l.next (r e) c.1.symm)⟩
    rintro rfl
    exact c.2 (h.omit pre (Nat.lt_succ_self n))

/-- A lower bound on distance gives that many compulsory centers.
Here the walk whose existence is assumed can be arbitrarily long. -/
public theorem Steps.compulsory (w : Steps R a n z) (r : ∀ ⦃a c⦄, R a c → R c a)
    (d : Diagonals R f) (h : MinimumSteps R a l z) :
    ∃ V : Finset A, l ≤ V.card ∧ ∀ x ∈ V, Compulsory R a z x := by
  let p : ∃ k, Steps R a k z := ⟨n,w⟩
  have q : MinimumSteps R a (Nat.find p) z := fun _ k => Nat.find_min' p k
  obtain ⟨V,s,a⟩ := q.compulsory r d (Nat.find_spec p)
  exact ⟨V,s.symm ▸ h (Nat.find_spec p),a⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
