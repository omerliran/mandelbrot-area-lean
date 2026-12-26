module

public import MandelbrotArea.BaseShiftBasic

/-!
# A deck transformation preserves the physical end label
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {i j : Idx} {g : ℂ → ℂ}

public theorem Layout.label (d : ClosedDeck S.proj g)
    (e : g '' (S.side i).arc = (S.side j).arc) : i = j := by
  obtain ⟨v,a,_,h⟩ := (S.endLift i).move (S.collars.port i) S.cover d
  have eq : shore v = shore (S.lift j) := h.trans e
  by_contra ne
  obtain ⟨z,m⟩ := a.toBank.connected.nonempty
  exact disjoint_left.mp (a.different (S.endLift j) (S.collars.separate ne)) m (eq ▸ m)

public theorem Layout.label_eq (e : S.side i = S.side j) : i = j := by
  apply Layout.label (S := S) (ClosedDeck.identity S.proj)
  rw [image_id,e]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
