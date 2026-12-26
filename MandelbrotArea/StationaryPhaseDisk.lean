module

public import MandelbrotArea.StationaryPhase
import MandelbrotArea.SurgeryMomentsBall
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The phase estimate on a disk

When the base coefficient stays away from zero, the quotient of the
variation by the base is holomorphic. Its modulus satisfies the area
submean inequality, while the real part satisfies the area mean identity.
-/

open Set MeasureTheory Metric Filter
open scoped Real

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- Write the phase in terms of the quotient by the base coefficient. -/
public lemma phase_eq {θ : ℂ} (ht : ‖θ‖ = 1) (s q : ℂ) (n : q ≠ 0) :
    phase θ s q = ‖q‖ * (‖θ*s/q‖ - (θ*s/q).re) := by
  have p := norm_pos_iff.mpr n
  rw [phase, norm_div, norm_mul, ht, one_mul, Complex.div_re,
    ← Complex.sq_norm, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

private lemma gap_submean {f : ℂ → ℂ} {x : ℂ} {r : ℝ} (rp : 0 < r)
    (an : AnalyticOnNhd ℂ f (closedBall x r)) :
    π*r^2 * (‖f x‖ - (f x).re) ≤ ∫ z in ball x r, ‖f z‖ - (f z).re := by
  have i := (an.continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have mean := Surgery.AreaMoments.ball_quadrature rp (an.mono ball_subset_closedBall) i
  have norm := norm_integral_le_integral_norm (μ:=volume.restrict (ball x r)) f
  rw [mean, norm_smul, Real.norm_of_nonneg (by positivity)] at norm
  have re : (∫ z in ball x r, (f z).re) = (∫ z in ball x r, f z).re := integral_re i
  have ir : IntegrableOn (fun z ↦ (f z).re) (ball x r) := i.re
  rw [integral_sub i.norm ir, re, mean, Complex.smul_re, smul_eq_mul, mul_sub]
  exact sub_le_sub norm le_rfl

/-- A lower bound for the coefficient and an upper bound for the total
phase give a pointwise estimate at the center of the disk. -/
public theorem phase_disk {θ : ℂ} (ht : ‖θ‖ = 1) {S q : ℂ → ℂ} {x : ℂ} {r c B : ℝ}
    (rp : 0 < r) (cp : 0 < c) (a : Differentiable ℂ S)
    (an : AnalyticOnNhd ℂ q (closedBall x r))
    (low : ∀ z ∈ closedBall x r, c ≤ ‖q z‖)
    (h : (∫ z in closedBall x r, phase θ (S z) (q z)) ≤ B) :
    ‖θ*S x / q x‖ - (θ*S x/q x).re ≤ B / (c*π*r^2) := by
  let f := fun z ↦ θ * S z / q z
  have ne : ∀ z ∈ closedBall x r, q z ≠ 0 :=
    fun z hz ↦ norm_pos_iff.mp (cp.trans_le (low z hz))
  have af : AnalyticOnNhd ℂ f (closedBall x r) := fun z hz ↦
    (analyticAt_const.mul (a.analyticAt z)).div (an z hz) (ne z hz)
  have i := (af.continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have gap : IntegrableOn (fun z ↦ ‖f z‖ - (f z).re) (ball x r) := i.norm.sub i.re
  have ip := (phase_continuousOn θ an.continuousOn a.continuous.continuousOn ne
    ).integrableOn_compact (μ:=volume) (isCompact_closedBall _ _)
  have cmp := setIntegral_mono_on (gap.const_mul c) (ip.mono_set ball_subset_closedBall)
    measurableSet_ball (fun z hz ↦ by
      have m := ball_subset_closedBall hz
      rw [phase_eq ht _ _ (ne z m)]
      exact mul_le_mul_of_nonneg_right (low z m) (sub_nonneg.mpr (Complex.re_le_norm _)))
  rw [integral_const_mul] at cmp
  have sub := setIntegral_mono_set ip (Eventually.of_forall fun _ ↦ phase_nn ht _ _)
    (Eventually.of_forall fun _ hz ↦ ball_subset_closedBall hz)
  rw [le_div_iff₀ (by positivity), mul_comm _ (c*π*r^2), mul_assoc c π, mul_assoc c]
  exact (mul_le_mul_of_nonneg_left (gap_submean rp af) cp.le).trans
    (cmp.trans (sub.trans h))

end
end MandelbrotArea.Periods.Stationary
