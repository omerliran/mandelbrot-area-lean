module

public import MandelbrotArea.CutoffStrip
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Area of the portion of a component certified by a finite test

The area theorem for the inverse multiplier map transfers a uniform
radius bound to the square of that radius times the component area.
-/

open Filter Set Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Grid
noncomputable section


open Dirichlet (g)

public theorem subdisk (U : ↑components) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    volume.real (g U '' ball 0 r) ≤ r^2 * volume.real U.val := by
  let a := inverseBranch (central U)
  have s := hasSum_volume_image_ball a.analytic a.injective r0 r1
  have t := hasSum_volume_image_ball_one a.analytic a.injective (by
    rw [show a.g '' _ = U.val from Dirichlet.image U]
    exact measure_ne_top_of_subset (component_sub U) Interior.finite_M)
  rw [show a.g '' _ = U.val from Dirichlet.image U] at t
  refine hasSum_le ?_ s (t.mul_left (r^2))
  intro k
  by_cases e : k = 0
  · simp [e]
  rw [mul_comm (r^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r0 r1.le (by omega)) (by positivity)

public theorem component_bound (U : ↑components) {x : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (x1 : x < 1) (l : 1/4 ≤ x^n) :
    volume.real (region n (selected n) ∩ U.val) ≤ x ^ period U * volume.real U.val := by
  let r := √(x ^ period U)
  have a : 0 ≤ r := Real.sqrt_nonneg _
  have b : r < 1 := by
    have h := pow_lt_one₀ hx x1 (period_pos U).ne'
    have e : r^2 = x ^ period U := Real.sq_sqrt (pow_nonneg hx _)
    nlinarith
  have s : region n (selected n) ∩ U.val ⊆ g U '' ball 0 r := by
    rintro c ⟨h,u⟩
    rw [← Dirichlet.image U] at u
    obtain ⟨z,hz,rfl⟩ := u
    refine ⟨z,mem_ball_zero_iff.mpr (Real.lt_sqrt_of_sq_lt ?_),rfl⟩
    obtain ⟨p,t⟩ := (inverseBranch (central U)).multiplier hz
    have e := inner_radius h p hx l
    rwa [Dirichlet.g,t,index,central_spec,Nat.sub_add_cancel (period_pos _)] at e
  have t := subdisk U a b
  rw [show r^2 = x ^ period U from Real.sq_sqrt (pow_nonneg hx _)] at t
  refine (measureReal_mono s ?_).trans t
  refine measure_ne_top_of_subset ?_ Interior.finite_M
  exact (image_mono (ball_subset_ball b.le)).trans ((Dirichlet.image U).subset.trans (component_sub U))

public theorem region_measurable (n : ℕ) (s : Finset (ℕ × ℕ)) : MeasurableSet (region n s) :=
  MeasurableSet.biUnion (Finset.countable_toSet s) (fun k _ ↦ cell_measurable n k)

end
end MandelbrotArea.Periods.Grid
