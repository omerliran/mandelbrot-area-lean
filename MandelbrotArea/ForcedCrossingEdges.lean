module

public import MandelbrotArea.ForcedCrossingCount
public import MandelbrotArea.ForcedCrossingGroups
public import MandelbrotArea.ForcedCrossingInject
public import MandelbrotArea.ForcedCrossingHit
public import MandelbrotArea.ForcedCrossingDisjoint
public import MandelbrotArea.ForcedCrossingWalk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Disjoint groups in any subrelation of the full graph
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {A : Type*} {R T : A → A → Prop} {f : A → A} {x y a b c z u v : A} {n l : ℕ}

/-- Take the shortest walk in the full relation, then restrict each
group of exits to the edges actually allowed. There is no diagonal
hypothesis on the restricted relation T. -/
public theorem Steps.crossings (w : Steps T a n z) (p : ∀ ⦃a c⦄, T a c → R a c)
    (r : ∀ ⦃a c⦄, R a c → R c a) (d : Diagonals R f) (h : MinimumSteps R a l z)
    (v : ∀ ⦃a c⦄, R a c → f a ≠ f c) :
    ∃ (V : Finset A) (E : A → Set A), l ≤ V.card ∧ Crossings T a z f V E := by
  have full := w.mono p
  obtain ⟨V,k,j⟩ := full.compulsory r d h
  let E := fun x => exitsTo R z x ∩ {y | T x y}
  refine ⟨V,E,k,?_,?_,?_,?_⟩
  · exact fun _ _ _ i => ⟨i.2,v i.1.1⟩
  · exact fun x u y l e g => Compulsory.separate r full (j x u) (j y l) e.1 g.1
  · exact fun x _ => (d.exit_inj r z x).mono inter_subset_left
  intro S n sub walk x hx
  obtain ⟨y,e,g⟩ := (j x hx).exit (fun _ _ hy => p (sub hy)) walk
  exact ⟨y,⟨e,sub g⟩,g⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
