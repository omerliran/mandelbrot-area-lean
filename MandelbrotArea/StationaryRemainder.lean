module

public import MandelbrotArea.StationaryTail
public import MandelbrotArea.DoublePoles
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine subtraction for far poles

After removing the constant and linear terms at the chart origin,
each principal part is bounded by an inverse cube of the distance to
its pole. The bound for their sum is independent of the number of marks.
-/

open Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {R M : ℝ} {a b w : ℂ}

private lemma pole_expansion (nz : a ≠ 0) (away : w-a ≠ 0) (b : ℂ) :
    pole a b w - ((1/a^2-b/a) + (2/a^3-b/a^2)*w) =
      w^2/a^3 * ((3*a-2*w)/(w-a)^2 + b*a/(w-a)) := by
  unfold pole
  field_simp
  ring

/-- Subtract the first two Taylor coefficients of one principal part. -/
public lemma pole_remainder (h : 1 ≤ R) (k : 1 ≤ M) (small : ‖w‖ ≤ R)
    (far : 2*R ≤ ‖a‖) (coef : ‖b‖ ≤ 132*M) :
    ‖pole a b w - ((1/a^2-b/a) + (2/a^3-b/a^2)*w)‖ ≤
      272 * ‖w‖^2 * M * (1 / ‖a‖^3) := by
  have diff := norm_sub_norm_le a w
  rw [norm_sub_rev] at diff
  have gap : 1 ≤ ‖w-a‖ := by linarith only [diff,h,small,far]
  have pos := zero_lt_one.trans_le gap
  have nz : a ≠ 0 := norm_pos_iff.mp (by linarith only [far,h])
  have first : ‖(3*a-2*w)/(w-a)^2‖ ≤ 8 := by
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos pos _)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat]
    linarith only [diff,small,far,mul_le_mul_of_nonneg_left gap pos.le]
  have second : ‖b*a/(w-a)‖ ≤ 2*‖b‖ := by
    rw [norm_div,norm_mul,div_le_iff₀ pos,mul_assoc,mul_left_comm 2 ‖b‖]
    have bound : ‖a‖ ≤ 2*‖w-a‖ := by linarith only [diff,small,far]
    exact mul_le_mul_of_nonneg_left bound (norm_nonneg b)
  have sum : ‖(3*a-2*w)/(w-a)^2 + b*a/(w-a)‖ ≤ 272*M :=
    (norm_add_le _ _).trans (by linarith only [first,second,coef,k])
  rw [pole_expansion nz (norm_pos_iff.mp pos),norm_mul,norm_div,norm_pow,norm_pow]
  exact (mul_le_mul_of_nonneg_left sum (by positivity)).trans_eq (by ring)

/-- The individual affine polynomials can be subtracted before summing.
This estimate also records quadratic vanishing in the chart coordinate. -/
public theorem affine_remainder (h : 1 ≤ R) (k : 1 ≤ M) (I : Finset ℕ) (e b : ℕ → ℂ)
    (coef : ∀ i ∈ I, ‖b i‖ ≤ 132*M) (far : ∀ i ∈ I, 2*R ≤ ‖e i‖) :
    let F := fun w ↦ ∑ i ∈ I, pole (e i) (b i) w
    AnalyticOnNhd ℂ F (ball 0 R) ∧ ∃ A B : ℂ, ∀ w : ℂ, ‖w‖ ≤ R →
      ‖F w - (A+B*w)‖ ≤ 272 * ‖w‖^2 * M * (∑ i ∈ I, 1 / ‖e i‖^3) := by
  dsimp only
  constructor
  · intro w hw
    refine Finset.analyticAt_fun_sum (f := fun i ↦ pole (e i) (b i)) I fun i hi ↦ ?_
    have lt := mem_ball_zero_iff.mp hw
    have n : w - e i ≠ 0 := sub_ne_zero.mpr (fun eq ↦ by
      rw [eq] at lt
      linarith only [lt,h,far i hi])
    unfold pole
    exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ n)).add
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) n)
  refine ⟨∑ i ∈ I, (1/(e i)^2-b i/e i), ∑ i ∈ I, (2/(e i)^3-b i/(e i)^2),?_⟩
  intro w hw
  rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦
    pole_remainder h k hw (far i hi) (coef i hi))

/-- A uniform affine approximation on the full closed disk for all
unit-separated configurations with bounded simple coefficients. -/
public theorem remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ (R M : ℝ), 1 ≤ R → 1 ≤ M → ∀ (I : Finset ℕ) (e b : ℕ → ℂ),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j)) →
      (∀ i ∈ I, ‖b i‖ ≤ 132*M) → (∀ i ∈ I, 2*R ≤ ‖e i‖) →
      let F := fun w ↦ ∑ i ∈ I, pole (e i) (b i) w
      AnalyticOnNhd ℂ F (ball 0 R) ∧ ∃ A B : ℂ, ∀ w : ℂ, ‖w‖ ≤ R →
        ‖F w - (A+B*w)‖ ≤ C * R^2 * M := by
  obtain ⟨C,pos,bound⟩ := tail
  refine ⟨272*C,by positivity,?_⟩
  intro R M h k I e b sep coef far
  obtain ⟨an,A,B,approx⟩ := affine_remainder h k I e b coef far
  refine ⟨an,A,B,?_⟩
  intro w hw
  have mass := bound I e sep 1 le_rfl (fun i hi ↦ by linarith only [far i hi,h])
  rw [div_one] at mass
  refine (approx w hw).trans ?_
  calc
    _ ≤ 272 * R^2 * M * C := mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by norm_num))
        (zero_le_one.trans k)) mass (by positivity) (by positivity)
    _ = _ := by ring

end
end MandelbrotArea.Periods.Stationary
