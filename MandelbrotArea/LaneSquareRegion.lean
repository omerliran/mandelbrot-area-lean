module

public import MandelbrotArea.LaneSquareBasic

/-!
# Interior times and avoidance of marks on a closed passage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx}

public theorem core_region (l : Lane S) (u t : I) :
    l.core u t ∈ S.region ↔ t ∈ Ioo (0 : I) 1 := by
  have h := l.rep.box_sub (Passage.leaf_box (l.along_mem u) t.property)
  refine (Passage.interior_iff h).trans ?_
  rw [band, mem_ofPred_eq, xy_im]
  rfl

public theorem core_miss (l : Lane S) (u t : I)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    l.core u t ∉ S.marks := by
  have rim (i : Idx) (z : ℂ) (h : ∃ w : ℂ, ‖w‖ = 1 ∧ S.chart i w = z) :
      z ∉ S.marks := by
    obtain ⟨w, hw, rfl⟩ := h
    have m := mem_closedBall_zero_iff.mpr hw.le
    have p := S.island_pool i (1/2) ((S.closedChart i).bij.mapsTo m)
    intro mark
    have e := (S.pool_mark d le_rfl p).mp mark
    have n := (S.closedChart i).inj m (mem_closedBall_self zero_le_one) e
    exact zero_ne_one (by rw [← hw, n, norm_zero])
  obtain ⟨i, j, front, back⟩ := l.rep.rim_labels
  rcases (show 0 ≤ t from t.property.1).eq_or_lt with h | low
  · subst t
    exact rim i _ (front _ (l.along_mem u))
  rcases (show t ≤ 1 from t.property.2).eq_or_lt with h | high
  · subst t
    exact rim j _ (back _ (l.along_mem u))
  exact disjoint_left.mp S.avoids_marks ((core_region l u t).mpr ⟨low, high⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
