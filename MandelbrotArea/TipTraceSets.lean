module

public import MandelbrotArea.TipTraceBasic

/-!
# The trace and the fixed set for a second clearance
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {K L : Set ℂ} {A : I × ℂ → ℂ}

public theorem Clearance.trace_data (h : Clearance S K L A) (c : IsCompact K)
    (d : IsCompact L) (l : L ⊆ S.region) :
    IsCompact (Clearance.traceSet A K) ∧ Disjoint (Clearance.traceSet A K) S.marks ∧
      IsCompact (Clearance.keep A K L) ∧ Clearance.keep A K L ⊆ S.region := by
  have a : Continuous (fun z : ℂ => A (1,z)) :=
    h.cont.comp (continuous_const.prodMk continuous_id')
  refine ⟨(isCompact_univ.prod c).image h.cont,disjoint_left.mpr ?_,d.union (c.image a),
    union_subset l (image_subset_iff.mpr h.finish)⟩
  rintro _ ⟨⟨t,z⟩,m,rfl⟩
  exact h.avoid t z m.2

public theorem Clearance.trace_subset (h : Clearance S K L A) : K ⊆ Clearance.traceSet A K :=
  fun z m => ⟨(0,z),⟨mem_univ _,m⟩,h.start z⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
