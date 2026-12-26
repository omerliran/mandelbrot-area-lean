module

public import MandelbrotArea.SquareHullBasic

/-!
# The outer boundary of the critical component maps to the frontier
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open Visits.Rescaling.Span

variable {H : Set ℂ} {a : ℂ}

public theorem rootPart_frontier (h : IsClosed (rootPart a H)) :
    MapsTo (quad a) (frontier (Envelope.solid (rootPart a H))) (frontier H) := by
  intro z hz
  have m : z ∈ rootPart a H := Envelope.rim h hz
  refine ⟨subset_closure (show quad a z ∈ H from rootPart_subset a H m), fun v =>
    hz.2 (interior_mono (Envelope.subset _) ?_)⟩
  have c : Continuous (quad a) := (continuous_id.pow 2).add continuous_const
  apply mem_interior_iff_mem_nhds.mpr
  unfold rootPart
  rw [connectedComponentIn_eq m]
  exact connectedComponentIn_mem_nhds ((c.tendsto z) (mem_interior_iff_mem_nhds.mp v))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
