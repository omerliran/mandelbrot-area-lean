module

public import MandelbrotArea.ForcedCrossingBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Groups of edges met by every walk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

/-- Groups of directed edges to test, one group per center.
Each group has a single initial label and projects injectively.
Distinct groups do not even share an unoriented edge. The test
against subrelations allows arbitrary walks, including repetitions. -/
public structure Crossings {A : Type*} (R : A → A → Prop) (a z : A) (f : A → A)
    (V : Finset A) (E : A → Set A) : Prop where
  edges : ∀ x ∈ V, ∀ y ∈ E x, R x y ∧ f x ≠ f y
  apart : ∀ x ∈ V, ∀ y ∈ V, y ∈ E x → x ∉ E y
  inject : ∀ x ∈ V, InjOn f (E x)
  hit : ∀ ⦃T : A → A → Prop⦄ ⦃n⦄, (∀ ⦃x y⦄, T x y → R x y) →
    Steps T a n z → ∀ x ∈ V, ∃ y ∈ E x, T x y

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
