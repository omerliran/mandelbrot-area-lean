module

public import MandelbrotArea.LaneDeformBasic

/-!
# Horizontal and vertical deformations inside a retained rectangle
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {s : ℝ}

public theorem acrossFloor_cont (s : ℝ) : Continuous (acrossFloor s) := by
  unfold acrossFloor
  rw [xy_eq]
  fun_prop

public theorem acrossFloor_maps (h : s ∈ E.baseInterval) (J : Set ℝ) :
    MapsTo (acrossFloor s) (univ ×ˢ E.retained J) (E.retained J) := by
  intro p hp
  apply Passage.retained_floor
  rw [← AffineMap.lineMap_apply_ring]
  exact (convex_Icc _ _).lineMap_mem h hp.2.1.2 p.1.property

public theorem riseFromFloor_cont : Continuous riseFromFloor := by
  unfold riseFromFloor
  rw [xy_eq]
  fun_prop

public theorem riseFromFloor_maps (E : Passage S) (J : Set ℝ) :
    MapsTo riseFromFloor (univ ×ˢ E.retained J) (E.retained J) := by
  intro p hp
  have s : p.2.re ∈ E.baseInterval := hp.2.1.2
  have t : p.2.im ∈ Icc (0 : ℝ) 1 := hp.2.1.1
  unfold riseFromFloor
  rcases hp.2.2 with e | m
  · rw [e, mul_zero]
    exact Passage.retained_floor s J
  · exact Passage.retained_leaf s m ⟨mul_nonneg p.1.property.1 t.1,
      (mul_le_of_le_one_left t.1 p.1.property.2).trans t.2⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
