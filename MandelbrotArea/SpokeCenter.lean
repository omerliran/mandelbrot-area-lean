module

public import MandelbrotArea.SpokeBasic

/-!
# Choosing a center off the punctures and keeping spokes in the disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {z x : ℂ} {K Z : Set ℂ} {C : ℂ → ℂ}

public theorem ClosedChart.off_center (d : ClosedChart C K) (s : Z.Finite) :
    ∃ F, ClosedChart F K ∧ F 0 ∉ Z := by
  have m : C 0 ∈ interior K := d.restrict.bij.mapsTo (mem_ball_self zero_lt_one)
  have i := infinite_of_mem_nhds _ (isOpen_interior.mem_nhds m)
  have n : ¬ interior K ⊆ Z := fun e => i (s.subset e)
  obtain ⟨y,h,v⟩ := not_subset.mp n
  obtain ⟨F,c,rfl⟩ := d.recenter h
  exact ⟨F,c,v⟩

public theorem ClosedChart.spoke_interior (d : ClosedChart C K) (m : z ∈ K)
    (u : x ∈ spoke C z) (n : x ≠ z) : x ∈ interior K := by
  obtain ⟨t,rfl⟩ := u
  have h : t ≠ 1 := by
    rintro rfl
    apply n
    simpa [closedCoord] using (invFunOn_pos (d.bij.surjOn m)).2
  exact d.restrict.bij.mapsTo (d.coord_in m (lt_of_le_of_ne (show t ≤ 1 from t.2.2) h))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
