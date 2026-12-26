module

public import MandelbrotArea.SpokeBasic

/-!
# Injectivity of spokes and uniqueness of their rim tips off the center
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {z w x : ℂ} {K : Set ℂ} {C : ℂ → ℂ}

private theorem ClosedChart.spoke_unit (d : ClosedChart C K) (m : z ∈ frontier K) :
    ‖invFunOn C (closedBall 0 1) z‖ = 1 := by
  have h := invFunOn_pos (d.bij.surjOn (d.compact.isClosed.frontier_subset m))
  refine le_antisymm (mem_closedBall_zero_iff.mp h.1) (not_lt.mp fun e => m.2 ?_)
  rw [← d.inside]
  exact ⟨_,mem_ball_zero_iff.mpr e,h.2⟩

public theorem ClosedChart.spoke_inj (d : ClosedChart C K) (m : z ∈ frontier K) :
    Injective (d.radiusPath (d.compact.isClosed.frontier_subset m)) := by
  intro t r e
  have k := d.compact.isClosed.frontier_subset m
  have eq := d.inj (d.coord_mem k t) (d.coord_mem k r) e
  have nz := norm_ne_zero_iff.mp ((d.spoke_unit m).trans_ne one_ne_zero)
  exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ nz eq))

public theorem ClosedChart.spoke_unique (d : ClosedChart C K)
    (m : z ∈ frontier K) (n : w ∈ frontier K)
    (u : x ∈ spoke C z) (v : x ∈ spoke C w) (h : x ≠ C 0) : z = w := by
  obtain ⟨t,rfl⟩ := u
  obtain ⟨r,eq⟩ := v
  have pos : 0 < t := by
    refine lt_of_le_of_ne t.property.1 ?_
    rintro rfl
    exact h (by simp [closedCoord])
  have l := d.compact.isClosed.frontier_subset m
  have k := d.compact.isClosed.frontier_subset n
  have e := d.inj (d.coord_mem l t) (d.coord_mem k r) eq.symm
  have same := (unit_ray_eq (d.spoke_unit m) (d.spoke_unit n) pos e).2
  exact (invFunOn_pos (d.bij.surjOn l)).2.symm.trans
    ((congrArg C same).trans (invFunOn_pos (d.bij.surjOn k)).2)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
