module

public import MandelbrotArea.ClosedChartBasic

/-!
# Interior of a disk parametrized past its boundary
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {K : Set ℂ} {f : ℂ → ℂ}

public theorem ClosedChart.inside (d : ClosedChart f K) : f '' disk = interior K := by
  have sub : disk ⊆ closedBall (0:ℂ) 1 := ball_subset_closedBall
  refine Subset.antisymm (interior_maximal ((image_mono sub).trans d.image.le)
    (chart_open isOpen_ball (d.reg.mono sub) (d.inj.mono sub))) ?_
  obtain ⟨r,l,a,b⟩ := d.extend
  have q : ball 0 r ∩ f ⁻¹' interior K ⊆ closedBall (0:ℂ) 1 := by
    rintro y ⟨m,h⟩
    obtain ⟨x,i,e⟩ := d.bij.surjOn (interior_subset h)
    exact (b (closedBall_subset_ball l i) m e) ▸ i
  have j := interior_maximal q (a.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_interior)
  rw [interior_closedBall'] at j
  intro y h
  obtain ⟨x,i,rfl⟩ := d.bij.surjOn (interior_subset h)
  exact ⟨x,j ⟨closedBall_subset_ball l i,h⟩,rfl⟩

public theorem ClosedChart.restrict (d : ClosedChart f K) : DiskMap f (interior K) := by
  rw [← d.inside]
  exact DiskMap.of_bij (d.reg.mono ball_subset_closedBall)
    (d.inj.mono ball_subset_closedBall).bijOn_image

end MandelbrotArea.Periods.Renorm.Coverage.Surface
