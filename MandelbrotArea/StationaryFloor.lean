module

public import MandelbrotArea.StationaryPositive
public import MandelbrotArea.StationaryFar
public import MandelbrotArea.StationaryCancel
public import MandelbrotArea.StationaryTail
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A lower mass bound for the normalized differential

Clear the poles in the closed disk of radius `16*R`. The
quarter circle stays a fixed distance from each mark, so clearing the
poles preserves a uniform lower bound there. Propagate that bound to
the test disk and use the upper bound on the product to return to the
original differential.
-/

open Set Filter Metric MeasureTheory
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

private lemma mass_comparison {R σ C : ℝ} {y : ℂ} {U Q : ℂ → ℂ}
    {J : Finset ℕ} {e : ℕ → ℂ} (sub : ball y σ ⊆ ball (0:ℂ) R)
    (eq : ∀ w ∈ ball (0:ℂ) R, (∀ i ∈ J, w ≠ e i) →
      U w = (∏ i ∈ J, (w-e i)^2) * Q w)
    (bound : ∀ w ∈ ball (0:ℂ) R, ‖∏ i ∈ J, (w-e i)^2‖ ≤ C)
    (int : IntegrableOn Q (ball y σ)) :
    (∫ w in ball y σ, ‖U w‖) ≤ C * ∫ w in ball y σ, ‖Q w‖ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (int.norm.const_mul C) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    (J.finite_toSet.image e).countable.ae_notMem _] with w hw avoid
  have h := sub hw
  rw [eq w h (fun _ hi he ↦ avoid ⟨_, hi, he.symm⟩), norm_mul]
  exact mul_le_mul_of_nonneg_right (bound w h) (norm_nonneg _)

/-- The mass on each test disk controls the common normalization, uniformly
in the number of marks and the position of the disk. -/
public theorem floor_mass {R σ : ℝ} (r : 1 ≤ R) (s : 0 < σ) (t : σ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {I : Finset ℕ} {e b : ℕ → ℂ} {h : ℕ} {M : ℝ} {Q : ℂ → ℂ},
      h ∈ I → e h = 0 →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j)) → 1 ≤ M →
      (∀ i ∈ I, ‖b i‖ ≤ 132*M) → (∀ w, Q w = ∑ i ∈ I, pole (e i) (b i) w) →
      (∀ w ∈ sphere (0:ℂ) (1/4), ‖Q w‖ ≤ 16*M) →
      (∃ w ∈ sphere (0:ℂ) (1/4), M ≤ ‖Q w‖) →
      ∀ y : ℂ, ‖y‖ ≤ R → IntegrableOn Q (ball y σ) →
        ε*M ≤ ∫ w in ball y σ, ‖Q w‖ := by
  have big : 1 ≤ 8*R := by linarith only [r]
  obtain ⟨L, l, far_part⟩ := far (8*R) big
  obtain ⟨N, count⟩ := disk_count (2*(8*R)) (by linarith only [r])
  obtain ⟨C, c, clear⟩ := cancel_poles N big l
  have cp := zero_lt_one.trans_le c
  obtain ⟨δ, dp, mass⟩ := positive r s t c (show 0 < (1/16:ℝ)^N by positivity)
  refine ⟨δ/C, div_pos dp cp, ?_⟩
  rintro I e b h M Q mem zero sep m coef form edge ⟨x, hx, hit⟩ y hy int
  let P := fun i ↦ ‖e i‖ ≤ 2*(8*R)
  let J := I.filter P
  let F := fun w ↦ ∑ i ∈ I.filter (fun i ↦ ¬ P i), pole (e i) (b i) w
  have j : J ⊆ I := Finset.filter_subset _ _
  have inside : ∀ i ∈ J, ‖e i‖ ≤ 2*(8*R) := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have n := count J e (fun i u k v ↦ sep i (j u) k (j v)) inside
  have split (w : ℂ) (_ : w ∈ ball (0:ℂ) (8*R)) :
      Q w = F w + ∑ i ∈ J, pole (e i) (b i) w := by
    rw [form, ← Finset.sum_filter_add_sum_filter_not I P, add_comm]
  obtain ⟨a, bound⟩ := far_part mem zero sep m coef form edge
  obtain ⟨U, an, top, eq, prod⟩ := clear m n inside (fun i hi ↦ coef i (j hi)) a bound split
  have near : ‖x‖ ≤ 1 := by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num
  have distx : ∀ i ∈ J, 1/4 ≤ dist x (e i) := by
    intro i hi
    by_cases same : i = h
    · rw [same, zero, mem_sphere.mp hx]
    have gap := sep h mem i (j hi) (Ne.symm same)
    rw [zero] at gap
    linarith only [dist_triangle (0:ℂ) x (e i), gap, mem_sphere.mp hx, dist_comm x (0:ℂ)]
  have lower : (1/16:ℝ)^N * M ≤ ‖U x‖ := by
    have hx' : x ∈ ball (0:ℂ) (8*R) :=
      mem_ball.mpr (by linarith only [mem_sphere.mp hx, r])
    rw [eq x hx' (fun i hi ↦ dist_pos.mp ((by norm_num : (0:ℝ) < 1/4).trans_le (distx i hi))),
      norm_mul]
    exact mul_le_mul (product_lower n distx) hit (zero_le_one.trans m) (norm_nonneg _)
  have sub : ball y σ ⊆ ball (0:ℂ) (8*R) := ball_subset_ball' (by
    rw [dist_zero_right]
    linarith only [r, t, hy])
  rw [div_mul_eq_mul_div, div_le_iff₀ cp, mul_comm _ C]
  exact (mass U M (zero_lt_one.trans_le m) an top ⟨x, near, lower⟩ y hy).trans
    (mass_comparison sub eq prod int)

end
end MandelbrotArea.Periods.Stationary
