module

public import MandelbrotArea.BaseShiftBasic

/-!
# Every lifted end is deck equivalent to a canonical side
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {S : Layout Idx}

public theorem Side.canonical (X : Side S) :
    ∃ (i : Idx) (g : ℂ → ℂ), ClosedDeck S.proj g ∧ g '' X.arc = (S.side i).arc := by
  obtain ⟨i,u,a,r⟩ := X.ideal
  obtain ⟨g,d,e⟩ := S.cover.collide S.domain (band_open _) (band_connected a.pos)
    a.toRaises (S.endLift i).toRaises
  refine ⟨i,g,d,?_⟩
  rw [r]
  apply a.toBank.push (S.endLift i).toBank d 0
  intro z j
  rw [Int.cast_zero, add_zero]
  exact e j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
