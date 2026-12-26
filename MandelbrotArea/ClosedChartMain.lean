module

public import MandelbrotArea.ClosedChartPull
public import MandelbrotArea.ClosedChartScale
public import MandelbrotArea.ClosedChartHoles
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind
public import Ray.Analytic.Log
public import Ray.Analytic.Analytic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MandelbrotArea.SquaringChart
public import MandelbrotArea.DiskLift

/-!
# Analytic parametrization through a full quadratic pullback
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {U V W K E : Set ℂ} {P C f g ψ φ : ℂ → ℂ}
  {R ε s t r : ℝ} {i j : Idx} {x y z : ℂ}

/-- A quadratic pullback whose critical value is interior to the target
admits an injective analytic chart past its rim, centered at zero. -/
public theorem ClosedChart.pull (d : ClosedChart φ K) (h : QuadraticLike f E V)
    (m : K ⊆ V) (v : f 0 ∈ interior K) :
    ∃ g, ClosedChart g (E ∩ f ⁻¹' K) ∧ g 0 = 0 := by
  obtain ⟨g,t,c⟩ := d.recenter v
  obtain ⟨u,a,b,_⟩ := t.pull_centered h m c
  exact ⟨u,a,b⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
