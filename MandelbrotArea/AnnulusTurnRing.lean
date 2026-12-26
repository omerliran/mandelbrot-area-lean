module

public import MandelbrotArea.AnnulusTurnMain
public import MandelbrotArea.AnnulusTurnChart
public import MandelbrotArea.PrimaryLiftClear
public import MandelbrotArea.ReturnWidthCycle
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
# Normalized round annuli and their circular loops
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U K : Set ℂ}
  {f g F P C : ℂ → ℂ} {h s t p r : ℝ} {x y z : ℂ}
  {γ β : I → ℂ} {H : I × I → ℂ}

/-- Height of the round annulus with inner radius R and outer radius
one, in coordinates of horizontal period one. -/
@[expose] public def annularHeight (R : ℝ) := Real.log (1/R) / (2*π)

@[expose] public def ringMap (g : ℂ → ℂ) (R : ℝ) (z : ℂ) := g ((R:ℂ) * wind z)
@[expose] public def turnAt (g : ℂ → ℂ) (R : ℝ) (u : I) := g ((R:ℂ) * wind (u:ℝ))

public theorem annular_pos (a : 0 < r) (b : r < 1) : 0 < annularHeight r :=
  div_pos (Real.log_pos ((one_lt_div a).mpr b)) (mul_pos zero_lt_two Real.pi_pos)

public theorem turn_wind (u : I) : ‖wind (u:ℝ)‖ = 1 :=
  wind_unit (Complex.ofReal_im _)

public theorem turn_closed : wind ((1:I):ℝ) = wind ((0:I):ℝ) := by
  simpa using wind_add 0 1

public theorem turn_cont : Continuous (fun u : I => wind (u:ℝ)) :=
  (continuous_iff_continuousAt.mpr fun z => (wind_reg z).continuousAt).comp
    (Complex.continuous_ofReal.comp continuous_subtype_val)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
