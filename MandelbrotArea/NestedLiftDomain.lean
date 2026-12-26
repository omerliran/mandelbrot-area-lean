module

public import MandelbrotArea.NestedLiftBasic

/-!
# Lifting the inclusion of nested exteriors
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {B D : Layout Idx}

public theorem NestedEnds.region (h : NestedEnds B D) : B.region ⊆ D.region := by
  intro z m
  exact (D.outside z).mpr fun i j => (B.outside z).mp m i (h.inside i j)

public theorem NestedEnds.inner_apart (h : NestedEnds B D) :
    Pairwise (fun i j => Disjoint (D.island i) (D.island j)) :=
  fun i j e => (h.apart e).mono (h.inside i) (h.inside j)

public theorem NestedEnds.marks (h : NestedEnds B D) : B.marks = D.marks :=
  congrArg range (funext h.same)

public theorem NestedEnds.lift (h : NestedEnds B D) : ∃ F, Raises D.proj B.proj disk F := by
  have m : MapsTo B.proj disk D.region := fun _ i => h.region (B.cover.into i)
  obtain ⟨i,e⟩ := D.cover.sheet (m center_disk)
  obtain ⟨F,a,-⟩ := D.cover.lift D.domain open_disk disk_simple B.cover.analytic m center_disk i e
  exact ⟨F,a⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
