module

public import MandelbrotArea.HullRailsBasic

/-!
# Positive verticals avoid the full lifted base
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {a b s u v : ℝ} {x : ℂ} {F G P : ℂ → ℂ} {n : ℕ} {T : Set ℂ}

public theorem Recovered.rise_off_foot (d : Recovered x n P (E.physical J) G F)
    (m : J ⊆ E.baseInterval) (i : s ∈ J) :
    Disjoint (E.rise G s '' Ioc 0 1) (E.foot G '' E.baseInterval) := by
  apply disjoint_left.mpr
  rintro _ ⟨t,j,rfl⟩ ⟨r,b,e⟩
  have w : t ∈ Icc (0:ℝ) 1 := ⟨j.1.le,j.2⟩
  have eq := d.inj (E.floor_physical J ⟨r,b,rfl⟩) (Passage.leaf_physical (m i) i w) e
  exact j.1.ne (Passage.leaf_joint b (m i) (left_mem_Icc.mpr zero_le_one) w eq).2

public theorem Flanks.in_disk (h : Flanks E G J T a b u v)
    (d : Recovered x n P (E.physical J) G F) (m : J ⊆ E.baseInterval) :
    E.rails G a b u v ⊆ disk := by
  rintro _ (⟨t,i,rfl⟩ | ⟨t,i,rfl⟩)
  · exact d.lift.into (Passage.leaf_physical (m h.left) h.left
      (Icc_subset_Icc le_rfl h.first.2 i))
  · exact d.lift.into (Passage.leaf_physical (m h.right) h.right
      (Icc_subset_Icc le_rfl h.last.2 i))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
