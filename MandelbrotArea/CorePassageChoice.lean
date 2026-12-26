module

public import MandelbrotArea.CorePassageBasic

/-!
# A passage is determined by its ordered pair of sides
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {E F : Passage S}

public theorem Side.join (X Y : Side S) (e : X.arc ≠ Y.arc) :
    ∃ E : Passage S, E.start = X ∧ E.finish = Y := by
  obtain ⟨p,q,k,h⟩ := X.orient.opposed Y.orient (X.apart Y e)
  exact ⟨⟨X,Y,e,p,q,k,h⟩,rfl,rfl⟩

public theorem Passage.unique (a : E.start = F.start) (b : E.finish = F.finish) : E = F := by
  obtain ⟨X,Y,_,p,q,k,h⟩ := E
  obtain ⟨X',Y',_,p',q',k',h'⟩ := F
  dsimp only at a b
  subst X' Y'
  obtain ⟨rfl,rfl,rfl⟩ := h.unique h'
  rfl

public theorem Passage.flip_flip (E : Passage S) : E.flip.flip = E :=
  Passage.unique rfl rfl

end MandelbrotArea.Periods.Renorm.Coverage.Surface
