module

public import MandelbrotArea.LaneTraceBasic

/-!
# Island visits of a capped lane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {l : Lane S} {u t : I} {i : Idx}

public theorem Gates.disk_time (P : Gates S) (s : t ∈ Ioo (0 : I) 1)
    (h : P.path l u t ∈ S.island i) :
    ∃ a r, (P.point l a).label = i ∧ P.path l u t = (P.point l a).cap u r := by
  rcases gate_times s with ⟨r, hr, rfl⟩ | ⟨a, r, _, rfl⟩
  · rw [P.at_core] at h
    exact (disjoint_left.mp (S.misses i) h ((core_region l u r).mpr hr)).elim
  · rw [P.at_cap] at h
    exact ⟨a, r, Layout.island_label P.apart (((P.point l a).cap_ok u P.apart).inside r) h,
      P.at_cap l a u r⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
