module

public import MandelbrotArea.LaneHistoryBasic

/-!
# Uniqueness at ordered endpoints excludes loops on carried lanes
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {H : Set (Lane S)} {γ : C(I,ℂ)}

public theorem Layout.carried_distinct [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (u : UniqueEnds S.marks (S.carried H)) (e : γ ∈ S.carried H) :
    γ 0 ≠ γ 1 := by
  intro loop
  have same := u e (carried_reverse e)
    (loop.trans (backPath_zero γ).symm) (loop.symm.trans (backPath_one γ).symm)
  obtain ⟨l, _, ends⟩ := e
  exact (Lane.station l).route.different (congrArg Side.arc ((ByEnds.reverse_iff ends d).mp same))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
