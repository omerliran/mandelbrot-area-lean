module

public import MandelbrotArea.OpenSeamMain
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
# Local openness of planar injections
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {r : ℝ} {z w : ℂ} {u t : I} {W : I × I → ℂ} {U : Set (I × I)}
  {f : ℂ → ℂ} {S : Set ℂ}

/-- Local openness for a planar injection on any open set. -/
public theorem open_image_plane (a : IsOpen S)
    (c : ContinuousOn f S) (i : InjOn f S) : IsOpen (f '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨r,p,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (a.mem_nhds hz)
  let g := fun w : ℂ => z + (r : ℂ) * w
  have m : MapsTo g (closedBall 0 1) S := by
    intro w hw
    apply h
    rw [mem_closedBall, dist_zero_right] at hw
    rw [mem_closedBall, dist_eq_norm]
    simp only [g, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le]
    exact mul_le_of_le_one_right p.le hw
  have j : Injective g := fun _ _ e =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') (add_left_cancel e)
  have u := disk_image_mem
    (c.comp (show Continuous g by unfold g; fun_prop).continuousOn m)
    (i.comp j.injOn m)
  have e : g 0 = z := by simp [g]
  rw [comp_apply,e] at u
  apply mem_of_superset u
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨g w,m hw,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
