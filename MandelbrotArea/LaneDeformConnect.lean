module

public import MandelbrotArea.LaneDeformBasic

/-!
# Connectedness through the complete floor of a passage
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx}

public theorem Passage.physical_eq (E : Passage S) (J : Set ℝ) :
    E.physical J = E.floorSet ∪ ⋃ s ∈ E.baseInterval ∩ J, E.leaf s '' Icc 0 1 := by
  refine Subset.antisymm ?_ (union_subset (E.floor_physical J) ?_)
  · rintro _ ⟨z,⟨m,h⟩,rfl⟩
    have e : E.leaf z.re z.im = E.start.chart z :=
      congrArg E.start.chart (Complex.ext (xy_re _) (xy_im _))
    rcases h with h | h
    · exact .inl ⟨z.re,m.2,by rwa [h] at e⟩
    · exact .inr (mem_iUnion₂.mpr ⟨z.re,⟨m.2,h⟩,z.im,m.1,e⟩)
  · exact iUnion₂_subset fun _ h => (leaf_physical h.1 h.2).image_subset

public theorem Passage.physical_connected (E : Passage S) (J : Set ℝ) :
    IsPreconnected (E.physical J) := by
  rcases eq_empty_or_nonempty (E.physical J) with e | ⟨_,z,h,rfl⟩
  · rw [e]
    exact isPreconnected_empty
  have foot : E.leaf z.re 0 ∈ E.floorSet := ⟨z.re,h.1.2,rfl⟩
  apply isPreconnected_of_forall (E.leaf z.re 0)
  intro y m
  rw [E.physical_eq] at m
  rcases m with b | v
  · exact ⟨_,E.floor_physical J,foot,b,E.floor_preconnected⟩
  obtain ⟨s,i,p⟩ := mem_iUnion₂.mp v
  exact ⟨_,union_subset (E.floor_physical J) (leaf_physical i.1 i.2).image_subset,
    .inl foot,.inr p,E.floor_preconnected.union (E.leaf s 0) ⟨s,i.1,rfl⟩
      ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩ (isPreconnected_Icc.image _ (leaf_cont i.1))⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
