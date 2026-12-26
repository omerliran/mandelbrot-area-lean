module

public import MandelbrotArea.ShoreChartSegment
public import MandelbrotArea.ShoreChartFixed

/-!
# Rigidity from the endpoints of two disjoint arcs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {b : ℂ} {P g : ℂ → ℂ} {A J : Set ℂ} {l r α β : ℝ}

/-- A nonidentity deck transformation fixing one endpoint pair would
force every other fixed endpoint to belong to that same pair. -/
public theorem ClosedDeck.force (d : ClosedDeck P g) (a : Segment b A l r)
    (j : Segment b J α β) (s : Disjoint A J)
    (f : ∀ z ∈ closure A \ A, g z = z) (k : ∀ z ∈ closure J \ J, g z = z) :
    EqOn g id (closedBall 0 1) := by
  rw [a.ends] at f
  rw [j.ends] at k
  by_contra nonid
  have unit := arcPoint_unit a.pole
  have inj := arcPoint_inj a.pole
  have sub {p q u v : ℝ} (lt : p < q)
      (first : ∀ x ∈ ({arcPoint b p, arcPoint b q} : Set ℂ), g x = x)
      (second : ∀ x ∈ ({arcPoint b u, arcPoint b v} : Set ℂ), g x = x) :
      ({u, v} : Set ℝ) ⊆ {p, q} := by
    intro t h
    have m : arcPoint b t ∈ ({arcPoint b u, arcPoint b v} : Set ℂ) := by
      simp only [mem_insert_iff, mem_singleton_iff] at h ⊢
      exact h.imp (congrArg _) (congrArg _)
    by_contra out
    have pt : p ≠ t := fun e => out (Or.inl e.symm)
    have qt : q ≠ t := fun e => out (Or.inr e.symm)
    exact nonid (d.three (unit p) (unit q) (unit t) (inj.ne lt.ne) (inj.ne pt) (inj.ne qt)
      (first _ (Or.inl rfl)) (first _ (Or.inr rfl)) (second _ m))
  exact interval_pair a.proper j.proper (a.both j s)
    (Subset.antisymm (sub j.proper k f) (sub a.proper f k))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
