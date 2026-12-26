module

public import MandelbrotArea.VerticalGapMain
public import MandelbrotArea.DiskIndexLift
public import MandelbrotArea.RescaleMotionSphere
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
# A disk perturbation at the two seams
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f : ℂ → ℂ} {y z : ℂ} {r : ℝ}

/-- Collapse the central half of a disk and taper to the antipodal map. -/
@[expose] public def seamScale (z : ℂ) : ℝ := max 0 (2 * ‖z‖ - 1)

@[expose] public def seamBack (z : ℂ) : ℂ := (-seamScale z) • z

@[expose] public def seamDiff (f : ℂ → ℂ) (y z : ℂ) : ℂ :=
  f z - f (seamBack z) - (1 - seamScale z) • (y - f 0)

public theorem seamScale_cont : Continuous seamScale := by
  unfold seamScale
  fun_prop

public theorem seamBack_cont : Continuous seamBack :=
  seamScale_cont.neg.smul continuous_id'

public theorem seamScale_nonneg (z : ℂ) : 0 ≤ seamScale z :=
  le_max_left _ _

public theorem seamScale_le (h : z ∈ closedBall (0 : ℂ) 1) : seamScale z ≤ 1 := by
  rw [mem_closedBall, dist_zero_right] at h
  exact max_le zero_le_one (by linarith)

public theorem seamBack_maps :
    MapsTo seamBack (closedBall (0 : ℂ) 1) (closedBall 0 1) := by
  intro z h
  have p := seamScale_le h
  rw [mem_closedBall, dist_zero_right] at h ⊢
  rw [seamBack, norm_smul, norm_neg, Real.norm_of_nonneg (seamScale_nonneg z)]
  exact (mul_le_of_le_one_left (norm_nonneg _) p).trans h

public theorem seamScale_unit (h : z ∈ sphere (0 : ℂ) 1) : seamScale z = 1 := by
  rw [mem_sphere, dist_zero_right] at h
  norm_num [seamScale, h]

public theorem seamBack_neg (h : z ∈ sphere (0 : ℂ) 1) : seamBack z = -z := by
  simp [seamBack, seamScale_unit h]

public theorem seamBack_ne (h : z ≠ 0) : seamBack z ≠ z := by
  intro b
  have q : (1 + seamScale z) • z = 0 := by
    rw [add_smul, one_smul]
    rw [seamBack, neg_smul] at b
    exact eq_neg_iff_add_eq_zero.mp b.symm
  exact (smul_ne_zero (by linarith [seamScale_nonneg z]) h) q

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
