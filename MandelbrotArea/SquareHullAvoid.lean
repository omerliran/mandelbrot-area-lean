module

public import MandelbrotArea.SquareHullBasic

/-!
# Excluding a connected set from a solid hull
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Visits.Rescaling.Span

variable {K Y : Set ℂ} {a : ℂ}

public theorem outside_of_connected (k : IsClosed K) (c : IsPreconnected Y)
    (v : Disjoint Y K) (h : a ∈ Y) (n : a ∉ Envelope.solid K) :
    Disjoint Y (Envelope.solid K) := by
  refine disjoint_left.mpr fun z i j => ?_
  obtain ⟨w,u,r⟩ := ClusterPath.attach c h n ⟨z,i,j⟩
  exact disjoint_left.mp v u (Envelope.rim k r)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
