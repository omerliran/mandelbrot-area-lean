module

public import MandelbrotArea.BaseShiftBasic

/-!
# Ordering opposite intervals with a common starting side
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {E F : Passage S}

public theorem Passage.order (a : E.start = F.start) (d : E ≠ F) :
    E.hi ≤ F.lo ∨ F.hi ≤ E.lo := by
  have u : Disjoint E.finish.arc F.finish.arc :=
    disjoint_left.mpr fun _ i j ↦ d (Passage.unique a (Side.arc_meet i j))
  have e := E.data
  rw [a] at e
  rcases e.intervals F.data E.finish.orient F.finish.orient u with r | r
  · exact .inl (div_le_div_of_nonneg_right
      (Real.log_le_log (e.near_pos.trans e.far) r) Real.pi_pos.le)
  · exact .inr (div_le_div_of_nonneg_right
      (Real.log_le_log (F.data.near_pos.trans F.data.far) r) Real.pi_pos.le)

public theorem Passage.same_lo (a : E.start = F.start) (b : E.lo = F.lo) : E = F := by
  by_contra d
  rcases Passage.order a d with r | r
  · exact E.sorted.not_ge (r.trans_eq b.symm)
  · exact F.sorted.not_ge (r.trans_eq b)

/-- A cut at the left endpoint of a passage misses every open base on that side. -/
public theorem Passage.endpoint (a : E.start = F.start) : F.lo ∉ E.base := by
  intro i
  have d : E ≠ F := fun e ↦ i.1.ne (congrArg Passage.lo e)
  rcases Passage.order a d with r | r
  · exact i.2.not_ge r
  · exact i.1.not_ge (F.sorted.le.trans r)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
