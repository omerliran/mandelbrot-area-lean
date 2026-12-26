module

public import MandelbrotArea.OmitRunBasic

/-!
# Total residual width after selecting directed passages
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type}

public theorem Layout.rest_total [Fintype Idx] (S : Layout Idx) [Fintype (Lane S)]
    (R : Set (Lane S × Bool)) :
    (∑ i, volume.real (S.rest i R)) = (∑ i, volume.real (S.gap i)) +
      ∑ k ∈ Finset.univ.filter (fun k : Lane S × Bool => k ∉ R), (k.1.rep.span - 2) := by
  have e (i : Idx) : volume.real (S.rest i R) = volume.real (S.gap i) +
      ∑ k ∈ Finset.univ.filter (fun k : Lane S × Bool => k ∉ R),
        volume.real ((Lane.station k).piece i) := by
    have selected := Finset.sum_subtype (p := fun k => k ∈ R) (F := inferInstance)
      (Finset.univ.filter (fun k => k ∈ R)) (by simp)
      (fun k => volume.real ((Lane.station k).piece i))
    apply add_right_cancel (b := ∑ k : ↥R, volume.real ((Lane.station k.val).piece i))
    rw [S.rest_sum i R, ← S.gap_sum i, add_right_comm, add_assoc, ← selected,
      Finset.sum_filter_add_sum_filter_not]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp_rw [Lane.piece_sum]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
