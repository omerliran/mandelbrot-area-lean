module

public import MandelbrotArea.BaseBufferBasic
import Mathlib.Tactic.NormNum

/-!
# A common open cover for both buffers within the retained base
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {U W J : Set ℝ}

public theorem buffers_cover (o : IsOpen J) (m : volume J ≠ ⊤)
    (u : U ⊆ J) (w : W ⊆ J) (p : volume.real U = 10) (q : volume.real W = 10) :
    ∃ K ⊆ J, IsOpen K ∧ U ⊆ K ∧ W ⊆ K ∧ volume.real K ≤ 24 := by
  have b : volume.real (U ∪ W) < 24 := by
    refine (measureReal_union_le U W).trans_lt ?_
    rw [p,q]
    norm_num
  have f := measure_ne_top_of_subset (union_subset u w) m
  have h : volume (U ∪ W) < ENNReal.ofReal 24 := (ENNReal.lt_ofReal_iff_toReal_lt f).mpr b
  obtain ⟨V,i,v,r⟩ := (U ∪ W).exists_isOpen_lt_of_lt _ h
  refine ⟨V ∩ J,inter_subset_right,v.inter o,
    subset_inter (subset_union_left.trans i) u,subset_inter (subset_union_right.trans i) w,?_⟩
  have k := (r.trans_le le_top).ne
  exact (measureReal_mono inter_subset_left k).trans
    ((ENNReal.lt_ofReal_iff_toReal_lt k).mp r).le

end MandelbrotArea.Periods.Renorm.Coverage.Surface
