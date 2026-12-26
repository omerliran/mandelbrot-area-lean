module

public import MandelbrotArea.BufferedLaneBasic

/-!
# Comparing starts and bounding visits for buffered lanes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {x p q : ℂ} {n h : ℕ}
  {U T : Set ℂ} {P : ℂ → ℂ}

public theorem BufferedLane.compare [Finite Idx] (d d' : BufferedLane A B x n U P h T)
    (k : p ∈ d.patch) (l : q ∈ d'.patch) (u₀ : d.G p = d'.G q) :
    d.start = d'.start ∨ d.start ∈ d'.visits ∨ d'.start ∈ d.visits := by
  obtain ⟨s, hs, bs, u, hu, au, rfl⟩ := k
  obtain ⟨t, ht, bt, v, hv, av, rfl⟩ := l
  exact d.data.common_point d'.data bs bt hs ht
    ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩ au av u₀

public theorem BufferedLane.size [Finite Idx] (d : BufferedLane A B x n U P h T) :
    d.visits.Finite ∧ d.visits.ncard ≤ 2*(h+1) :=
  d.data.early_pool d.target h

end MandelbrotArea.Periods.Renorm.Coverage.Surface
