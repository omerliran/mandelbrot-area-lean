module

public import MandelbrotArea.LaneTraceBasic

/-!
# Noncentral points in a mark chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {z : ℂ}

public theorem Layout.chart_unmarked
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (i : Idx) (s : z ∈ disk) (n : z ≠ 0) :
    S.chart i z ∈ S.island i ∧ S.chart i z ∉ S.marks := by
  have h : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall s
  have m := (S.closedChart i).bij.mapsTo h
  refine ⟨m, fun p => n ?_⟩
  exact (S.closedChart i).inj h (mem_closedBall_self zero_le_one)
    ((S.pool_mark d le_rfl (S.island_pool i (1/2) m)).mp p)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
