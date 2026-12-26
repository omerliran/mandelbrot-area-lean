module

public import MandelbrotArea.BufferedLaneBasic

/-!
# Starting points and labels for buffered lanes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {x z : ℂ} {n h : ℕ}
  {U T : Set ℂ} {P : ℂ → ℂ}

public theorem BufferedLane.start_point (d : BufferedLane A B x n U P h T) :
    ∃ z ∈ d.start, z ∈ disk := by
  obtain ⟨z, k⟩ := (Layout.lifted_path d.data.start.lifted).nonempty
  exact ⟨z, k, Layout.lifted_sub d.data.start.lifted k⟩

public theorem BufferedLane.label_eq (d d' : BufferedLane A B x n U P h T)
    (k : z ∈ d.start) (l : z ∈ d'.start) : d.label = d'.label :=
  Layout.island_label d.data.layout.apart
    (d.data.start.over d.data.recovers.sheet k)
    (d'.data.start.over d'.data.recovers.sheet l)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
