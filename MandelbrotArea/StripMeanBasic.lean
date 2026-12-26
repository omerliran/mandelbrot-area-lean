module

public import MandelbrotArea.EndStripBand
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
# Real increments on horizontal strips
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f g : ℂ → ℂ} {h H p q r s t x y a b : ℝ} {z : ℂ}

/-- Analytic map on a horizontal strip with a real translation increment. -/
public structure StripShift (f : ℂ → ℂ) (h p q : ℝ) : Prop where
  pos : 0 < p
  reg : AnalyticOnNhd ℂ f (band h)
  step : ∀ z ∈ band h, f (z+p) = f z + q

/-- Horizontal integral of the height over one period. -/
@[expose] public def heightIntegral (f : ℂ → ℂ) (p t : ℝ) :=
  ∫ x : ℝ in 0..p, (f ((x:ℂ)+(t:ℂ)*Complex.I)).im

public theorem line_mem (u : t ∈ Ioo 0 h) (x : ℝ) :
    (x:ℂ) + (t:ℂ)*Complex.I ∈ band h := by
  simpa [band] using u

public theorem StripShift.cont (d : StripShift f h p q) (u : t ∈ Ioo 0 h) :
    Continuous (fun x : ℝ => f ((x:ℂ)+(t:ℂ)*Complex.I)) :=
  d.reg.continuousOn.comp_continuous (f := fun x : ℝ => (x:ℂ)+(t:ℂ)*Complex.I)
    (by fun_prop) (line_mem u)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
