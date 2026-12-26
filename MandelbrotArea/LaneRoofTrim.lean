module

public import MandelbrotArea.LaneRoofBasic

/-!
# Removing verticals through finitely many exceptional points
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {T : Set ℂ}

public theorem Passage.trimmed_loss (E : Passage S) (k : T.Finite) :
    (E.middle \ E.trimmed T).Finite := by
  have one (z : ℂ) :
      {s ∈ E.baseInterval | ∃ t ∈ Icc (0 : ℝ) 1, E.leaf s t = z}.Subsingleton := by
    rintro s ⟨hs,t,ht,e⟩ r ⟨hr,y,hy,g⟩
    exact (leaf_joint hs hr ht hy (e.trans g.symm)).1
  apply (k.biUnion (fun z _ => (one z).finite)).subset
  intro s h
  by_contra n
  exact h.2 ⟨h.1,fun t ht hit => n (mem_iUnion₂.mpr
    ⟨_,hit,Ioo_subset_Icc_self h.1,t,ht,rfl⟩)⟩

public theorem Passage.trimmed_open (E : Passage S) (k : T.Finite) :
    IsOpen (E.trimmed T) := by
  have sub : E.trimmed T ⊆ E.middle := fun _ h => h.1
  rw [← Set.sdiff_sdiff_cancel_left sub]
  exact isOpen_Ioo.sdiff (E.trimmed_loss k).isClosed

end MandelbrotArea.Periods.Renorm.Coverage.Surface
