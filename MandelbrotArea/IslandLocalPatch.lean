module

public import MandelbrotArea.IslandLocalBasic

/-!
# Path connected relative neighborhoods in a closed chart
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {B U : Set ℂ} {z : ℂ} {C : ℂ → ℂ}

public theorem ClosedChart.path_patch (d : ClosedChart C B) (i : z ∈ B)
    (u : U ∈ 𝓝 z) :
    ∃ V ∈ 𝓝[B] z, IsPathConnected V ∧ V ⊆ B ∩ U := by
  obtain ⟨w,m,rfl⟩ := d.bij.surjOn i
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp
    ((d.reg w m).continuousAt.preimage_mem_nhds u)
  let D := closedBall (0 : ℂ) 1
  have outside : IsCompact (C '' (D \ ball w r)) :=
    ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      (d.reg.continuousOn.mono sdiff_subset)
  have avoid : C w ∉ C '' (D \ ball w r) := by
    rintro ⟨v,⟨h,n⟩,eq⟩
    exact n (by rw [d.inj h m eq]; exact mem_ball_self pos)
  refine ⟨C '' (D ∩ ball w r),?_,?_,?_⟩
  · refine mem_nhdsWithin.mpr ⟨_,outside.isClosed.isOpen_compl,avoid,?_⟩
    rintro y ⟨n,b⟩
    obtain ⟨v,h,rfl⟩ := d.bij.surjOn b
    exact ⟨v,⟨h,by_contradiction fun e => n ⟨v,⟨h,e⟩,rfl⟩⟩,rfl⟩
  · have path : IsPathConnected (D ∩ ball w r) :=
      ((convex_closedBall _ _).inter (convex_ball _ _)).isPathConnected
        ⟨w,m,mem_ball_self pos⟩
    exact path.image' (d.reg.continuousOn.mono inter_subset_left)
  rintro _ ⟨v,⟨h,e⟩,rfl⟩
  exact ⟨d.bij.mapsTo h,sub e⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
