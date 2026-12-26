module

public import MandelbrotArea.StationaryChart
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normalization at a separated double pole

In an affine chart the double pole retains its leading coefficient.
After removing the pole, the value and derivative at zero control
the maximum on the circle of radius one quarter.
-/

open Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- The identity holds even at the marks, by cancellation of the nonzero scale. -/
public theorem pull_chart {r : ℝ} (p : ℕ) (X B : ℕ → ℂ) (a : ℂ) (pos : 0 < r) :
    pull (differential p X B) (chart a r) =
      fun w ↦ ∑ i ∈ Finset.range p, pole (coord a r (X i)) ((r:ℂ) * B i) w := by
  funext w
  rw [pull, (chart_deriv a r w).deriv, differential, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have n := Complex.ofReal_ne_zero.mpr pos.ne'
  have d : chart a r w - X i = (r:ℂ) * (w - coord a r (X i)) := by
    rw [chart, coord, mul_sub, mul_div_cancel₀ _ n]
    ring
  rw [pole, pole, d, mul_pow, mul_add, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 n),
    ← mul_div_assoc, sq (r:ℂ), mul_assoc, mul_div_mul_left _ _ n]

private lemma peak_bound {H : ℂ → ℂ} (a : AnalyticOnNhd ℂ H (ball 0 1)) (v : H 0 = 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ‖deriv H 0‖ ≤ 4*M ∧
      (∀ w ∈ closedBall (0:ℂ) (1/4), ‖H w‖ ≤ M) ∧
      (∃ w ∈ sphere (0:ℂ) (1/4), M ≤ ‖H w‖) := by
  have p : (0:ℝ) < 1/4 := by norm_num
  have sub : closedBall (0:ℂ) (1/4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have d := a.differentiableOn.diffContOnCl_ball sub
  obtain ⟨y, m, top⟩ := (isCompact_sphere (0:ℂ) (1/4)).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr p.le)
    (a.continuousOn.norm.mono (sphere_subset_closedBall.trans sub))
  have edge : ∀ w ∈ sphere (0:ℂ) (1/4), ‖H w‖ ≤ ‖H y‖ := fun _ h ↦ top h
  have disk : ∀ w ∈ closedBall (0:ℂ) (1/4), ‖H w‖ ≤ ‖H y‖ := by
    rw [← closure_ball _ p.ne']
    refine fun _ h ↦ Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball d ?_ h
    rw [frontier_ball _ p.ne']
    exact edge
  refine ⟨‖H y‖, ?_, ?_, disk, y, m, le_rfl⟩
  · simpa only [v, norm_one] using disk 0 (mem_closedBall_self p.le)
  · have s := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p d edge
    rw [le_div_iff₀ p] at s
    linarith only [s]

/-- Removing the double pole at the origin gives a holomorphic function
whose maximum at radius one quarter also bounds the simple coefficient. -/
public theorem peak {I : Finset ℕ} {e b : ℕ → ℂ} {h : ℕ} {Q : ℂ → ℂ}
    (mem : h ∈ I) (zero : e h = 0)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ dist (e i) (e j))
    (form : Q = fun w ↦ ∑ i ∈ I, pole (e i) (b i) w) :
    ∃ (M : ℝ) (H : ℂ → ℂ), 1 ≤ M ∧ ‖b h‖ ≤ 4*M ∧ AnalyticOnNhd ℂ H (ball 0 1) ∧
      (∀ w ∈ ball (0:ℂ) 1, w ≠ 0 → H w = w^2 * Q w) ∧
      (∀ w ∈ closedBall (0:ℂ) (1/4), ‖H w‖ ≤ M) ∧
      (∃ w ∈ sphere (0:ℂ) (1/4), M ≤ ‖H w‖) := by
  let R := fun w ↦ ∑ i ∈ I.erase h, pole (e i) (b i) w
  have an : AnalyticOnNhd ℂ R (ball 0 1) := by
    intro w hw
    refine Finset.analyticAt_fun_sum (f := fun i ↦ pole (e i) (b i)) _ fun i hi ↦ ?_
    obtain ⟨ne, mi⟩ := Finset.mem_erase.mp hi
    have dst := sep i mi h mem ne
    rw [zero] at dst
    have n : w - e i ≠ 0 := sub_ne_zero.mpr (fun eq ↦ dst.not_gt (eq ▸ mem_ball.mp hw))
    unfold pole
    exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ n)).add
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) n)
  let H := fun w : ℂ ↦ 1 + b h * w + w^2 * R w
  have a : AnalyticOnNhd ℂ H (ball 0 1) := fun w hw ↦
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      ((analyticAt_id.pow 2).mul (an w hw))
  have d : deriv H 0 = b h := by
    have r := (an 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt
    have j := hasDerivAt_id' (0:ℂ)
    simpa using ((((j.const_mul (b h)).const_add 1).fun_add ((j.fun_pow 2).fun_mul r)).deriv)
  obtain ⟨M, lo, coef, bound, hit⟩ := peak_bound a (by simp [H])
  rw [d] at coef
  refine ⟨M, H, lo, coef, a, ?_, bound, hit⟩
  intro w _ nw
  simp only [form]
  rw [← Finset.add_sum_erase _ _ mem, zero, pole, sub_zero, mul_add]
  change 1 + b h * w + w^2 * R w = w^2 * (1 / w^2 + b h / w) + w^2 * R w
  field_simp

end
end MandelbrotArea.Periods.Stationary
