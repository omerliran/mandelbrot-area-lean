module

public import MandelbrotArea.CutoffArea
public import MandelbrotArea.Lambert
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A generating-function upper bound for every certified inner area

Each period is discounted by a power of x. In particular the exact
area deficit at x is bounded by the deficit of the finite test.
-/

open Filter Set Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Grid
noncomputable section


open scoped ENNReal

variable {x : ℝ} {n : ℕ}

private lemma bound_raw (hx : 0 ≤ x) (x1 : x < 1) (l : 1/4 ≤ x^n) :
    volume (region n (selected n)) ≤ ∑' p, ENNReal.ofReal (x^p) * volume (layer p) := by
  let S := region n (selected n)
  rw [← weighted_components (fun p ↦ ENNReal.ofReal (x^p))]
  have e : S = ⋃ U : ↑components, S ∩ U.val := by
    rw [← inter_iUnion,components_cover]
    exact (inter_eq_self_of_subset_left (selected_subset n)).symm
  change volume S ≤ _
  rw [e]
  apply (measure_iUnion_le _).trans
  refine ENNReal.tsum_le_tsum fun U ↦ ?_
  have a := component_bound U hx x1 l
  have f := measure_ne_top_of_subset (component_sub U) Interior.finite_M
  simpa only [measureReal_def,ENNReal.ofReal_mul (pow_nonneg hx _),
    ENNReal.ofReal_toReal f,ENNReal.ofReal_toReal (measure_ne_top_of_subset inter_subset_right f)]
    using ENNReal.ofReal_le_ofReal a

public theorem discount (hx : 0 ≤ x) (x1 : x < 1) (l : 1/4 ≤ x^n) :
    (inside n:ℝ) ≤ ∑' p, x^p * volume.real (layer p) := by
  have t : ∑' p, ENNReal.ofReal (x^p) * volume (layer p) ≤ volume attracting := by
    rw [attracting,← union_layer,measure_iUnion layer_disjoint layer_measurable]
    apply ENNReal.tsum_le_tsum
    intro p
    exact mul_le_of_le_one_left' (by simpa using (pow_le_one₀ hx x1.le (n := p)))
  have f : volume attracting ≠ ⊤ := measure_ne_top_of_subset all_subset Interior.finite_M
  have e := ENNReal.toReal_mono (ne_top_of_le_ne_top f t) (bound_raw hx x1 l)
  rw [ENNReal.tsum_toReal_eq (f := fun p ↦ ENNReal.ofReal (x^p) * volume (layer p)) (fun p ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top_of_subset (show layer p ⊆ M from sdiff_subset.trans (test_subset p)) Interior.finite_M))] at e
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hx _)] at e
  rw [inside_area]
  exact e

public theorem discounts_sum (hx : 0 ≤ x) (x1 : x < 1) :
    Summable (fun p ↦ x^p * volume.real (layer p)) :=
  period_sum.summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun _ ↦ mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ hx x1.le))

public theorem discount_linear (hx : 0 ≤ x) (x1 : x < 1) (l : 1/4 ≤ x^n) :
    (inside n:ℝ) ≤ x * volume.real attracting := by
  refine (discount hx x1 l).trans ?_
  rw [attracting,← sum_area,← tsum_mul_left]
  refine (discounts_sum hx x1).tsum_le_tsum ?_ (period_sum.summable.mul_left _)
  intro p
  cases p with
  | zero => simp [layer_zero]
  | succ p =>
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hx (pow_le_one₀ hx x1.le)) measureReal_nonneg

public theorem discount_lambert (hx : 0 ≤ x) (x1 : x < 1) (l : 1/4 ≤ x^n) :
    (inside n:ℝ) ≤ 2 * L x - 4 * L (x^2) := by
  rw [lambert_difference hx x1]
  refine (discount hx x1 l).trans ((discounts_sum hx x1).tsum_le_tsum ?_ ?_)
  · intro p
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr ?_) measureReal_nonneg
    nlinarith [pow_nonneg hx p,pow_le_one₀ hx x1.le (n := p)]
  · refine period_sum.summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_
    intro p
    exact mul_le_of_le_one_right measureReal_nonneg
      ((div_le_iff₀ (by positivity)).mpr (by linarith [pow_le_one₀ hx x1.le (n := p)]))

end
end MandelbrotArea.Periods.Grid
