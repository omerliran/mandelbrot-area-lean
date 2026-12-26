module

public import MandelbrotArea.StartIslandBasic

/-!
# The bottom of a passage lies on one rim and lifts into one component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {x : ℂ} {n : ℕ} {i : Idx} {t : ℝ}

public theorem Passage.foot_rim (E : Passage A) :
    ∃ i, ∀ s ∈ E.baseInterval, E.leaf s 0 ∈ frontier (A.island i) := by
  obtain ⟨j,_,rim,_⟩ := E.rim_labels
  refine ⟨j,fun s hs => ?_⟩
  obtain ⟨w,unit,tip⟩ := rim s hs
  have d := A.closedChart j
  have hw := mem_closedBall_zero_iff.mpr unit.le
  rw [← tip, frontier, ← d.inside]
  refine ⟨subset_closure (d.bij.mapsTo hw),?_⟩
  rintro ⟨v,hv,eq⟩
  have e := d.inj (ball_subset_closedBall hv) hw eq
  exact unit.not_lt (e ▸ (show ‖v‖ < 1 from mem_ball_zero_iff.mp hv))

public theorem Recovered.foot_component (d : Recovered x n P (E.physical J) G F)
    (l : ∀ s ∈ E.baseInterval, P (E.foot G s) ∈ B.island i)
    (b : t ∈ E.baseInterval) :
    MapsTo (E.foot G) E.baseInterval (islandAt P (B.island i) (E.foot G t)) := by
  have c : IsPathConnected E.baseInterval := (convex_Icc _ _).isPathConnected ⟨t,b⟩
  have m : MapsTo (E.foot G) E.baseInterval (overIsland P (B.island i)) :=
    fun s hs => ⟨d.foot_into hs,l s hs⟩
  intro s hs
  exact ((c.joinedIn t b s hs).map d.foot_cont).mono m.image_subset

end MandelbrotArea.Periods.Renorm.Coverage.Surface
