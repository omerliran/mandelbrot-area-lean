module

public import MandelbrotArea.HoleLayoutMain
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
# Univalent charts extending past the unit circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {U V W K E : Set ℂ} {P C f g ψ φ : ℂ → ℂ}
  {R ε s t r : ℝ} {i j : Idx} {x y z : ℂ}

/-- Parametrization on a neighborhood of the closed disk. -/
public structure ClosedChart (f : ℂ → ℂ) (K : Set ℂ) : Prop where
  extend : ∃ r : ℝ, 1 < r ∧ AnalyticOnNhd ℂ f (ball 0 r) ∧ InjOn f (ball 0 r)
  image : f '' closedBall 0 1 = K

namespace ClosedChart

public theorem reg (d : ClosedChart f K) : AnalyticOnNhd ℂ f (closedBall 0 1) := by
  obtain ⟨_,l,a,-⟩ := d.extend
  exact a.mono (closedBall_subset_ball l)

public theorem inj (d : ClosedChart f K) : InjOn f (closedBall 0 1) := by
  obtain ⟨_,l,-,b⟩ := d.extend
  exact b.mono (closedBall_subset_ball l)

public theorem bij (d : ClosedChart f K) : BijOn f (closedBall 0 1) K := by
  rw [← d.image]
  exact d.inj.bijOn_image

public theorem compact (d : ClosedChart f K) : IsCompact K := by
  rw [← d.image]
  exact (isCompact_closedBall _ _).image_of_continuousOn d.reg.continuousOn

end ClosedChart

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
