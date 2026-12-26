module

public import MandelbrotArea.IslandHullBasic

/-!
# Excluding the interior of an island from the projected hull component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {B K U : Set ℂ} {C P : ℂ → ℂ} {a x : ℂ}

public theorem Projection.part_excludes (q : Projection U P) (o : IsOpen U)
    (d : ClosedChart C B) (i : a ∈ interior B) (n : a ∉ U)
    (k : IsCompact K) (b : K ⊆ disk)
    (e : ∀ z ∈ K, z ∈ islandAt P B x → P z ∉ interior B) :
    Disjoint (interior B) (projectedPart P B x K) := by
  have sub := solid_in_disk k b
  have c := q.analytic.continuousOn
  have compact := (q.islands o d).compact c d.compact.isClosed (Envelope.compact k) sub x
  have closed : IsClosed (projectedPart P B x K) :=
    (compact.image_of_continuousOn (c.mono (inter_subset_left.trans sub))).isClosed
  have miss : a ∉ projectedPart P B x K := by
    rintro ⟨z,h,rfl⟩
    exact n (q.into (sub h.1))
  have out : interior B ⊆ (projectedPart P B x K)ᶜ := by
    refine d.connected_inside.isPreconnected.subset_of_closure_inter_subset
      closed.isOpen_compl ⟨a,i,miss⟩ ?_
    rw [closure_compl]
    rintro _ ⟨edge,inside⟩ ⟨z,⟨hz,j⟩,rfl⟩
    have near := q.part_near o d k j ⟨hz,fun t => e z t j inside⟩
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp inside)] at near
    exact edge (mem_interior_iff_mem_nhds.mpr near)
  exact disjoint_left.mpr fun _ h => out h

end MandelbrotArea.Periods.Renorm.Coverage.Surface
