module

public import MandelbrotArea.EndStripBasic

/-!
# Escape of a lift at an omitted value
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U V : Set ℂ} {x : ℂ} {P f g : ℂ → ℂ}

/-- The image of each smaller closed disk is compact and misses the
limiting value. The lift therefore eventually leaves every such disk. -/
public theorem Projection.escape (p : Projection U P) (v : Raises P f V g)
    (c : ContinuousAt f x) (d : f x ∉ U) :
    Tendsto (fun z => ‖g z‖) (𝓝[V] x) (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have sub : closedBall (0 : ℂ) r ⊆ disk := closedBall_subset_ball hr
    have compact := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (p.analytic.continuousOn.mono sub)
    have miss : f x ∉ P '' closedBall 0 r := by
      rintro ⟨a, ha, e⟩
      exact d (e ▸ p.into (sub ha))
    filter_upwards [eventually_mem_nhdsWithin,
      c.continuousWithinAt.eventually (compact.isClosed.isOpen_compl.eventually_mem miss)]
      with z hz avoid
    exact lt_of_not_ge fun h ↦ avoid ⟨g z, mem_closedBall_zero_iff.mpr h, v.over z hz⟩
  · filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact (mem_ball_zero_iff.mp (v.into hz)).trans hr

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
