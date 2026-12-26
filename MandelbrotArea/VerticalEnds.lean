module

public import MandelbrotArea.VerticalBasic

/-!
# The lifted endpoints and open middle of a buffered vertical
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {s : ℝ}

public theorem Passage.vertical_start (E : Passage S) (s : ℝ) :
    E.verticalLift s 0 ∈ E.start.arc :=
  E.start.orient.from_axis (show xy (s, 0) ∈ axis from xy_im (s, 0))

public theorem Passage.vertical_finish (u : s ∈ E.baseInterval) :
    E.verticalLift s 1 ∈ E.finish.arc := by
  have lid := E.box_sub (leaf_box u (right_mem_Icc.mpr zero_le_one))
  exact on_lid (xy_im (s, 1)) (wide_base lid.2)

public theorem Passage.leaf_inside (u : s ∈ E.baseInterval) :
    MapsTo (E.leaf s) (Ioo 0 1) S.region := by
  intro t h
  have box := leaf_box u (Ioo_subset_Icc_self h)
  exact (interior_iff (E.box_sub box)).mpr (hline_in h s)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
