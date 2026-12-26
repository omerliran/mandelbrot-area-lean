module

public import MandelbrotArea.OpenSeamOdd
public import MandelbrotArea.OpenSeamSphere
public import MandelbrotArea.OpenSeamMin
public import MandelbrotArea.OpenSeamDiff
public import MandelbrotArea.OpenSeamAvoid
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
# The image of a disk is a neighborhood at its center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f : ℂ → ℂ} {y z : ℂ} {r : ℝ}

/-- A disk embedding has image containing a neighborhood of the image
of its center. The proof allows arbitrary continuous behavior along seams. -/
public theorem disk_image_mem (c : ContinuousOn f (closedBall 0 1))
    (i : InjOn f (closedBall 0 1)) :
    f '' closedBall 0 1 ∈ 𝓝 (f 0) := by
  obtain ⟨r,p,h⟩ := seam_min c i
  apply mem_of_superset (ball_mem_nhds (f 0) p)
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  obtain ⟨z,hz,e⟩ := seam_odd_zero (seamDiff_cont c y)
    (seamDiff_odd f y) seam_antipodal
  rcases le_total ‖z‖ (1/2) with l|l
  · rw [seamDiff_inner f y l] at e
    exact ⟨z,hz,sub_eq_zero.mp e⟩
  · exact (seamDiff_ne hz (h z hz l) hy e).elim

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
