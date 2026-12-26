module

public import MandelbrotArea.EndReversalBasic

/-!
# A single deck transformation can exchange only coincident sides
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S}

public theorem SameEnds.exchange (h : SameEnds X Y Y X) : X = Y := by
  apply Side.arc_ext
  by_contra n
  obtain ⟨p,q,k,d⟩ := X.orient.opposed Y.orient (X.apart Y n)
  let E : Passage S := ⟨X,Y,n,p,q,k,d⟩
  exact E.no_flip (SameEnds.related (R := E) (T := E.flip) h)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
