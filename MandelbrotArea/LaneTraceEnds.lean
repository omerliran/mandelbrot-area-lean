module

public import MandelbrotArea.LaneTraceBasic

/-!
# Marks at the endpoints of capped lane paths
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx}

public theorem Gates.start (P : Gates S) (l : Lane S) (u : I) :
    P.path l u 0 ∈ S.marks :=
  ⟨(P.point l false).label, (P.join l u).zero.symm⟩

public theorem Gates.finish (P : Gates S) (l : Lane S) (u : I) :
    P.path l u 1 ∈ S.marks :=
  ⟨(P.point l true).label, (P.join l u).one.symm⟩

public theorem Gates.away (P : Gates S) (l : Lane S) (u t : I) (h : t ∈ Ioo (0 : I) 1) :
    P.path l u t ∉ S.marks :=
  (P.join l u).avoids t h.1.ne' h.2.ne

end MandelbrotArea.Periods.Renorm.Coverage.Surface
