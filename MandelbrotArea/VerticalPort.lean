module

public import MandelbrotArea.VerticalBasic

/-!
# Rim values of the two ends of a closed vertical
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {s r : ℝ}

/-- One island chart supplies all the rim values along a side. -/
public theorem Side.rim_points (X : Side S) :
    ∃ i, ∀ z ∈ X.arc, ∃ w : ℂ, ‖w‖ = 1 ∧ S.chart i w = rimValue S.proj z := by
  obtain ⟨i, u, d, h⟩ := X.ideal
  refine ⟨i, ?_⟩
  rw [h]
  rintro _ ⟨x, a, rfl⟩
  exact ⟨wind x, wind_unit a, (d.rim (S.collars.port i) S.cover a).symm⟩

/-- At either endpoint the physical leaf uses the inside limit of the projection. -/
public theorem Passage.leaf_rim (_u : s ∈ E.baseInterval) (_q : r = 0 ∨ r = 1) :
    E.leaf s r = rimValue S.proj (E.start.lift (xy (s,r))) := rfl

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
