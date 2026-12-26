module

public import MandelbrotArea.ForcedCrossingBasic

/-!
# Distinct projections of possible last departures
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {A : Type*} {R : A → A → Prop} {f : A → A} {x a b z : A}

/-- The two walks to the target form a detour avoiding the departure vertex. -/
private theorem exit_diagonal (d : Diagonals R f) (r : ∀ ⦃a c⦄, R a c → R c a)
    (i : a ∈ exitsTo R z x) (j : b ∈ exitsTo R z x) (q : a ≠ b) :
    R a b ∧ f a ≠ f b :=
  d (r i.1) j.1 q (i.2.trans (j.2.back r))

public theorem Diagonals.exit_inj (d : Diagonals R f) (r : ∀ ⦃a c⦄, R a c → R c a)
    (z x : A) : InjOn f (exitsTo R z x) := by
  intro a i b j h
  by_contra q
  exact (exit_diagonal d r i j q).2 h

public theorem Diagonals.exit_adj (d : Diagonals R f) (r : ∀ ⦃a c⦄, R a c → R c a)
    (i : a ∈ exitsTo R z x) (j : b ∈ exitsTo R z x) (q : a ≠ b) : R a b :=
  (exit_diagonal d r i j q).1

end MandelbrotArea.Periods.Renorm.Coverage.Windows
