module

public import MandelbrotArea.LaneSquareBasic

/-!
# Joint injectivity of the closed lane rectangles
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {l k : Lane S} {u t r v : I}

public theorem core_joint (e : l.core u t = k.core v r) :
    l = k ∧ u = v ∧ t = r := by
  have a := Passage.leaf_box (l.along_mem u) t.property
  have b := Passage.leaf_box (k.along_mem v) r.property
  have same : l = k := by
    by_contra ne
    exact disjoint_left.mp (Lane.boxes S ne) ⟨_,a,e⟩ ⟨_,b,rfl⟩
  subst k
  have eq := l.rep.box_inj a b e
  rw [xy_eq] at eq
  have h := Complex.equivRealProdCLM.symm.injective eq
  exact ⟨rfl,l.along_inj (congrArg Prod.fst h),Subtype.ext (congrArg Prod.snd h)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
