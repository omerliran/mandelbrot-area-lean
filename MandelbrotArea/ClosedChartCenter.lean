module

public import MandelbrotArea.ClosedChartRoom
public import MandelbrotArea.ClosedChartMob
public import MandelbrotArea.ClosedChartInner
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
# Recentering a closed chart at an arbitrary interior mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {U V W K E : Set ℂ} {P C f g ψ φ : ℂ → ℂ}
  {R ε s t r : ℝ} {i j : Idx} {x y z : ℂ}

/-- Recenter an analytically parametrized closed disk without changing
the disk or losing injectivity across the rim. -/
public theorem ClosedChart.recenter (a : ClosedChart f K) (m : x ∈ interior K) :
    ∃ g, ClosedChart g K ∧ g 0 = x := by
  obtain ⟨z,h,rfl⟩ := a.restrict.bij.surjOn m
  obtain ⟨r,l,b,i⟩ := a.extend
  have c := (mob_chart h).compose isOpen_ball (closedBall_subset_ball l) b i
  rw [a.image] at c
  exact ⟨_,c,by simp⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
