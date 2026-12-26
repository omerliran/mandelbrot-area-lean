module

public import MandelbrotArea.LaneRoofBasic

/-!
# The bottom of a passage lies on one disk boundary
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {M : Set ℂ} {D : ℂ → Set ℂ}

public theorem Passage.floor_edge (E : Passage S) (q : S.AtDisks M D) :
    ∃ a ∈ M, E.floorSet ⊆ frontier (D a) := by
  obtain ⟨i, _, rim, _⟩ := E.rim_labels
  refine ⟨_, q.center i, ?_⟩
  rw [q.islands]
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨w, unit, tip⟩ := rim s hs
  have d := S.closedChart i
  have hw := mem_closedBall_zero_iff.mpr unit.le
  change E.leaf s 0 ∈ frontier (S.island i)
  rw [← tip, frontier, ← d.inside]
  refine ⟨subset_closure (d.bij.mapsTo hw), ?_⟩
  rintro ⟨v, hv, e⟩
  have eq := d.inj (ball_subset_closedBall hv) hw e
  exact unit.not_lt (eq ▸ (show ‖v‖ < 1 from mem_ball_zero_iff.mp hv))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
