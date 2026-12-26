module

public import MandelbrotArea.PrimitiveCoverageBasic
public import MandelbrotArea.CoverageFrontier
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coverage and planar nullity of infinitely primitive parameters
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
/-- The center coverage inequality for every parameter with arbitrarily
deep nested primitive quadratic-like restrictions. No quantitative
hypothesis on the given disks, periods or separation is required. -/
public theorem primitive_coverage {c : ℂ} (h : PrimitiveInfinite c) : Ample c := by
  obtain ⟨α,C,ε,p,q,u,a⟩ := finite_room
  exact Windows.ample_of_finite h p q u
    ((eventually_ge_atTop 2).mono (fun m t => a m t))

/-- Planar nullity of the full class of infinitely primitive parameters. -/
public theorem primitive_null : volume {c : ℂ | PrimitiveInfinite c} = 0 :=
  measure_mono_null (fun _ h => primitive_coverage h) Landing.all_ample_null

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
