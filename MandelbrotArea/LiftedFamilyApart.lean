module

public import MandelbrotArea.LiftedFamilyBasic

/-!
# Uniqueness of the lifted island through a given point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P : ℂ → ℂ} {U Y Z : Set ℂ} {z : ℂ} {i : Idx}

public theorem PuncturedLayout.through (q : PuncturedLayout B U P)
    (k : Y ∈ B.lifted P) (a : z ∈ Y) (b : P z ∈ B.island i) :
    Y = islandAt P (B.island i) z := by
  obtain ⟨j,w,_,rfl⟩ := k
  have eq : j = i := Layout.island_label q.apart (islandAt_sub _ _ _ a).2 b
  rw [← eq, islandAt_eq a]

public theorem PuncturedLayout.disjoint (q : PuncturedLayout B U P)
    (k : Y ∈ B.lifted P) (l : Z ∈ B.lifted P) (e : Y ≠ Z) :
    Disjoint Y Z := by
  obtain ⟨j,w,_,rfl⟩ := k
  refine disjoint_left.mpr fun z a b => e ?_
  have base : P z ∈ B.island j := (islandAt_sub _ _ _ a).2
  exact (islandAt_eq a).symm.trans (q.through l b base).symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
