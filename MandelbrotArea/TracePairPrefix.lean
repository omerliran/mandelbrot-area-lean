module

public import MandelbrotArea.TracePairBasic

/-!
# A closed middle prefix meets its starting component and enters the hull
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G : ℂ → ℂ} {U K Y : Set ℂ} {x : ℂ} {n : ℕ} {i : Idx}
  {s t : ℝ}

public theorem LiftedLane.prefix (d : LiftedLane E B x n U P G F J i Y)
    (j : s ∈ J) (p : t ∈ Ioc (0:ℝ) 1)
    (m : E.rise G s '' Ioc 0 t ⊆ addedRegion K) :
    let L := E.rise G s '' Icc 0 t
    IsPreconnected L ∧ (L ∩ Y).Nonempty ∧ L ⊆ Y ∪ Envelope.solid K ∧
    E.rise G s t ∈ L ∧ E.rise G s t ∈ Envelope.solid K := by
  have c : ContinuousOn (E.rise G s) (Icc 0 t) :=
    (d.recovers.rise_cont (d.sub j) j).mono (Icc_subset_Icc_right p.2)
  have start : E.rise G s 0 ∈ Y := d.start.feet (d.sub j)
  refine ⟨isPreconnected_Icc.image _ c, ⟨_, ⟨0, left_mem_Icc.mpr p.1.le, rfl⟩, start⟩,
    ?_, ⟨t, right_mem_Icc.mpr p.1.le, rfl⟩, (m ⟨t, ⟨p.1, le_rfl⟩, rfl⟩).1⟩
  rintro _ ⟨r, hr, rfl⟩
  rcases hr.1.eq_or_lt with eq | pos
  · subst r
    exact .inl start
  · exact .inr (m ⟨r, ⟨pos, hr.2⟩, rfl⟩).1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
