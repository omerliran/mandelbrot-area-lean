module

public import MandelbrotArea.NestedBandStage
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# An embedded horizontal band and its periodic lift
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f g : ℂ → ℂ} {p q s t u v a b c r : ℝ} {x y z : ℂ} {n : ℤ}

/-- The strip injection covers two whole horizontal levels and
the band between them. Its low tail remains below both levels. -/
public structure StripWindow (f : ℂ → ℂ) (p q a b : ℝ) : Prop
    extends StripShift f 1 p q where
  inj : InjOn f (band 1)
  into : MapsTo f (band 1) (band 1)
  start : 0 < a
  span : a < b
  stop : b < 1
  low : ∃ δ > 0, MapsTo f (band δ) (band a)
  fill : {z : ℂ | a ≤ z.im ∧ z.im ≤ b} ⊆ f '' band 1

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
