module

public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith

/-!
# A mean estimate for an exterior quotient

The constant Laurent coefficient of a function holomorphic near
infinity on the punctured sphere is the same on every exterior circle.
This turns a bound on the norm minus the real part into an integral
bound. The Cauchy kernel then controls the entire numerator on a disk.
-/

open Set Metric Real

namespace MandelbrotArea.Periods.Stationary

variable {f S q : ℂ → ℂ} {R₀ R : ℝ}

private lemma exterior_average (a : AnalyticOnNhd ℂ f {z : ℂ | R₀ < ‖z‖}) :
    ∃ γ : ℂ, ∀ t : ℝ, R₀ < t → 0 < t → circleAverage f 0 t = γ := by
  have eq {r t : ℝ} (hr : R₀ < r) (rp : 0 < r) (le : r ≤ t) :
      circleAverage f 0 t = circleAverage f 0 r := by
    rw [circleAverage_eq_circleIntegral (rp.trans_le le).ne',circleAverage_eq_circleIntegral rp.ne']
    congr 1
    refine Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      rp le countable_empty (a.continuousOn.mono ?_) ?_
    · intro z hz
      exact hr.trans_le (le_of_not_gt fun h ↦ hz.2 (mem_ball_zero_iff.mpr h))
    · intro z hz
      have out : r < ‖z‖ := lt_of_not_ge fun h ↦ hz.1.2 (mem_closedBall_zero_iff.mpr h)
      exact (a z (hr.trans out)).differentiableAt
  let r := max R₀ 0 + 1
  have hr : R₀ < r := (le_max_left ..).trans_lt (lt_add_one _)
  have rp : 0 < r := (le_max_right ..).trans_lt (lt_add_one _)
  refine ⟨circleAverage f 0 r,fun t ht tp ↦ ?_⟩
  rcases le_total r t with le | le
  · exact eq hr rp le
  exact (eq ht tp le).symm

private lemma half_disk (ent : Differentiable ℂ S) (rp : 0 < R) {x : ℂ}
    (small : ‖x‖ ≤ R/2) :
    ‖S x‖ ≤ 2 * circleAverage (fun z ↦ ‖S z‖) 0 R := by
  have inner : x ∈ ball (0:ℂ) |R| := by
    rw [abs_of_pos rp,mem_ball_zero_iff]
    exact small.trans_lt (half_lt_self rp)
  have far (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) : R/2 ≤ ‖z - x‖ := by
    linarith only [small,mem_sphere_zero_iff_norm.mp hz,norm_sub_norm_le z x]
  let F (z : ℂ) := ((z - 0) / (z - x)) • S z
  have cont : ContinuousOn F (sphere (0:ℂ) R) := by
    refine ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) ?_).smul ent.continuous.continuousOn
    exact fun z hz ↦ norm_pos_iff.mp ((half_pos rp).trans_le (far z hz))
  have eq : circleAverage F 0 R = S x := ent.diffContOnCl.circleAverage_smul_div inner
  rw [← eq]
  refine norm_circleAverage_le_circleAverage_norm.trans ?_
  have it := ent.continuous.norm.continuousOn.circleIntegrable (c := 0) rp.le
  apply (circleAverage_mono (cont.norm.circleIntegrable rp.le)
    (it.const_smul (a := (2:ℝ))) ?_).trans_eq
  · rw [circleAverage_smul,smul_eq_mul]
  rw [abs_of_pos rp]
  intro z hz
  change ‖F z‖ ≤ 2 * ‖S z‖
  unfold F
  rw [norm_smul,sub_zero,norm_div,mem_sphere_zero_iff_norm.mp hz]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_iff₀ ((half_pos rp).trans_le (far z hz))]
  linarith only [far z hz]

/-- Control the numerator on the half disk from the exterior quotient.
The additive constant depends on the functions and unit factor alone. -/
public theorem exterior_mean {θ : ℂ}
    (aq : AnalyticOnNhd ℂ q {z : ℂ | R₀ < ‖z‖}) (ent : Differentiable ℂ S)
    (unit : ‖θ‖ = 1) (nz : ∀ z : ℂ, R₀ < ‖z‖ → q z ≠ 0) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ R : ℝ, R₀ < R → 0 < R → ∀ M B : ℝ, 0 ≤ M →
      (∀ z ∈ sphere (0:ℂ) R, ‖q z‖ ≤ M) →
      (∀ z ∈ sphere (0:ℂ) R, ‖θ * S z / q z‖ - (θ * S z / q z).re ≤ B) →
      ∀ x : ℂ, ‖x‖ ≤ R/2 → ‖S x‖ ≤ 2*M*(B+G) := by
  let F (z : ℂ) := θ * S z / q z
  have a : AnalyticOnNhd ℂ F {z : ℂ | R₀ < ‖z‖} :=
    fun z hz ↦ (analyticAt_const.mul (ent.analyticAt z)).div (aq z hz) (nz z hz)
  obtain ⟨γ,avg⟩ := exterior_average a
  refine ⟨‖γ‖,norm_nonneg _,?_⟩
  intro R ext rp M B mp bound gap x small
  have off (z) (hz : z ∈ sphere (0:ℂ) R) : R₀ < ‖z‖ :=
    ext.trans_eq (mem_sphere_zero_iff_norm.mp hz).symm
  have ct : ContinuousOn F (sphere (0:ℂ) R) := a.continuousOn.mono fun z hz ↦ off z hz
  have re : CircleIntegrable (Complex.reCLM ∘ F) 0 R :=
    (Complex.reCLM.continuous.comp_continuousOn ct).circleIntegrable rp.le
  have it := (circleIntegrable_const B 0 R).add re
  have h : circleAverage (fun z ↦ ‖S z‖) 0 R ≤ M * (B + ‖γ‖) := by
    refine (circleAverage_mono (ent.continuous.norm.continuousOn.circleIntegrable rp.le)
      (it.const_smul (a := M)) ?_).trans ?_
    · rw [abs_of_pos rp]
      intro z hz
      have val : ‖S z‖ = ‖q z‖ * ‖F z‖ := by
        unfold F
        rw [norm_div,norm_mul,unit,one_mul,
          mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (nz z (off z hz)))]
      change ‖S z‖ ≤ M * (B + (F z).re)
      rw [val]
      exact (mul_le_mul_of_nonneg_right (bound z hz) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (gap z hz)) mp)
    rw [circleAverage_smul,smul_eq_mul,circleAverage_add (circleIntegrable_const ..) re,
      circleAverage_const,Complex.reCLM.circleAverage_comp_comm (ct.circleIntegrable rp.le),avg R ext rp]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Complex.re_le_norm γ)) mp
  rw [mul_assoc]
  exact (half_disk ent rp small).trans (mul_le_mul_of_nonneg_left h zero_le_two)

end MandelbrotArea.Periods.Stationary
