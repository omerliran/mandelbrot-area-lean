module

public import MandelbrotArea.VisitWordMain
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
# Retracting a slightly larger target without crossing punctures
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {P C G F : ℂ → ℂ} {U V W B K Y Z T : Set ℂ}
  {x y z : ℂ} {r R : ℝ} {t : I} {L : I → ℂ} {H : I × I → ℂ}

/-- A chart is grown just enough to contain a low strip and no
additional puncture. All punctures in it belong to the old interior. -/
public structure Grown (C : ℂ → ℂ) (B V : Set ℂ) (R r : ℝ) : Prop where
  chart : ClosedChart C B
  large : 1 < r
  analytic : AnalyticOnNhd ℂ C (ball 0 r)
  inj : InjOn C (ball 0 r)
  into : MapsTo C (ball 0 r) (ball 0 R)
  punctures : ∀ z ∈ ball (0:ℂ) r, C z ∈ V → z ∈ disk

/-- Clip to a radius moving from r down to 1. -/
@[expose] public def clipAt (r : ℝ) (s : I) (z : ℂ) :=
  radialCut (r + s.val * (1-r)) z

/-- The formula on the enlarged target disk. -/
@[expose] public def clipChart (C : ℂ → ℂ) (r : ℝ) (s : I) (z : ℂ) :=
  C (clipAt r s (invFunOn C (ball 0 r) z))

public theorem clip_radius (p : 1 < r) (s : I) :
    1 ≤ r + s.val * (1-r) := by
  nlinarith only [s.property.2,p]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
