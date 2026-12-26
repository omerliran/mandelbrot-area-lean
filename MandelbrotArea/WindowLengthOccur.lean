module

public import MandelbrotArea.WindowLengthBasic

/-!
# Gaps avoid every buffered middle in their period window
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {x : ℝ} {i : Idx}

public theorem Layout.omits (m : x ∈ S.gap i) (a : E.start = S.side i) : x ∉ E.middle := by
  intro h
  have l := Passage.lo_in a (S.clear_seam i) (E.middle_sub h) m.1
  let T : Entry S := ⟨i,E,a,l⟩
  obtain ⟨k,e⟩ := Lane.station_all T (Passage.long_of_mem h)
  apply m.2
  refine mem_iUnion.mpr ⟨k,?_⟩
  rw [← e,Entry.piece,ite_eq_left (show i = T.label from rfl)]
  exact h

end MandelbrotArea.Periods.Renorm.Coverage.Surface
