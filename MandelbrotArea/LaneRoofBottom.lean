module

public import MandelbrotArea.LaneRoofBasic

/-!
# The entire bottom arc of a lane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {Z : Set ℂ}

private theorem floor_cont (E : Passage S) :
    ContinuousOn (fun s => E.leaf s 0) E.baseInterval := by
  have c : Continuous (fun s : ℝ => xy (s, 0)) := by rw [xy_eq]; fun_prop
  exact E.box_cont.comp c.continuousOn (fun _ h =>
    Passage.leaf_box h (left_mem_Icc.mpr zero_le_one))

public theorem Passage.floor_compact (E : Passage S) : IsCompact E.floorSet :=
  isCompact_Icc.image_of_continuousOn (floor_cont E)

public theorem Passage.floor_preconnected (E : Passage S) : IsPreconnected E.floorSet :=
  isPreconnected_Icc.image _ (floor_cont E)

public theorem Lane.floor_branches (l : Lane S) (n : Disjoint l.rep.floorSet Z) :
    ∃ C, HasBranches Z l.rep.floorSet C := by
  have cp : Continuous (fun u : I => (u, (0 : I))) := continuous_id.prodMk continuous_const
  let γ : C(I,ℂ) := ⟨_, l.core_cont.comp cp⟩
  have i : Injective γ := fun u v e =>
    (core_joint (show l.core u 0 = l.core v 0 from e)).2.1
  have r : range γ = l.rep.floorSet := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨l.along u, l.along_mem u, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    let u : I := ⟨(s - (l.rep.lo+1)) / ((l.rep.hi-1) - (l.rep.lo+1)),
      div_nonneg (sub_nonneg.mpr hs.1) l.depth.le,
      (div_le_one l.depth).mpr (sub_le_sub hs.2 le_rfl)⟩
    have e : l.along u = s := by
      unfold along u
      dsimp only
      rw [mul_div_cancel₀ _ l.depth.ne', add_comm, sub_add_cancel]
    exact ⟨u, congrArg (fun x => l.rep.leaf x 0) e⟩
  rw [← r] at n ⊢
  exact HasBranches.on_arc i n

end MandelbrotArea.Periods.Renorm.Coverage.Surface
