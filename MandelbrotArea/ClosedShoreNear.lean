module

public import MandelbrotArea.ShoreChartSegment
public import MandelbrotArea.ShoreChartFixed

/-!
# Both sides of a common endpoint on the circle
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {b x : ℂ} {A J : Set ℂ} {l r α β : ℝ}

public theorem Segment.beside (p : Segment b A l r) (k : Segment b J α β)
    (s : Disjoint A J) (i : x ∈ closure A) (j : x ∈ closure J) :
    ∀ᶠ y in 𝓝 x, ‖y‖ = 1 → y = x ∨ y ∈ A ∨ y ∈ J := by
  rw [p.full] at i
  obtain ⟨t,h,rfl⟩ := i
  have n : arcPoint b t ≠ b := bend_miss p.pole (arcPoint_ne t)
  have c : Tendsto (linearize b) (𝓝 (arcPoint b t)) (𝓝 t) := by
    simpa only [linearize_arcPoint p.pole] using (linearize_cont n).tendsto
  have v := interval_sides p.proper k.proper (p.both k s) h (k.closed.mp j)
  filter_upwards [eventually_ne_nhds n,c.eventually v] with y q a e
  rw [← arcPoint_linearize p.pole q e,p.mem,k.mem]
  exact a.imp_left (congrArg (arcPoint b))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
