module

public import MandelbrotArea.LiftedFamilyBasic

/-!
# Compact intersections and hull avoidance for lifted islands
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P : ℂ → ℂ} {U K Y : Set ℂ}

public theorem PuncturedLayout.inter_compact (q : PuncturedLayout B U P)
    (l : Y ∈ B.lifted P) (k : IsCompact K) (b : K ⊆ disk) :
    IsCompact (K ∩ Y) := by
  obtain ⟨i, z, _, rfl⟩ := l
  have d := B.closedChart i
  exact (q.proj.islands q.domain d).compact q.proj.analytic.continuousOn d.compact.isClosed k b z

public theorem PuncturedLayout.miss (q : PuncturedLayout B U P)
    (l : Y ∈ B.lifted P) (k : IsCompact K) (b : K ⊆ disk) (u : Disjoint Y K) :
    Disjoint Y (Envelope.solid K) := by
  obtain ⟨i, _, _, rfl⟩ := l
  obtain ⟨a, ha, n⟩ := q.omitted i
  exact q.proj.island_outside q.domain (B.closedChart i) ha n k b u

end MandelbrotArea.Periods.Renorm.Coverage.Surface
