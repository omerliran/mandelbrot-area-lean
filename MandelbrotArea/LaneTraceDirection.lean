module

public import MandelbrotArea.LaneTraceBasic

/-!
# Recovering the chart radius and the full cap from a trace point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {l : Lane S} {u t : I}
  {i : Idx} {z : ℂ} {a : Bool}

public theorem Gate.from_chart (p : Gate l a) (f : p.label = i)
    (m : z ∈ disk) (h : S.chart i z = p.cap u t) :
    z = (t.val : ℂ) * p.dir u ∧
    ∀ r : I, S.chart i ((r.val : ℂ) * p.dir u) = p.cap u r := by
  subst i
  exact ⟨(S.closedChart p.label).inj (ball_subset_closedBall m) (p.input u t) h, fun _ => rfl⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
