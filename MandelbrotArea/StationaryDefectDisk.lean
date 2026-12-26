module

public import MandelbrotArea.StationaryScaledBudget
import MandelbrotArea.SurgeryMomentsBall
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of a relative pullback on a smaller disk

The triangle defect controls the difference between the modulus and
the real part. The disk mean of the real part recovers the center
value, and the mean on disks about interior points bounds their values.
-/

open Set MeasureTheory Metric Filter
open scoped Real

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- Relative change of the coefficient under pullback. -/
@[expose] public def relative (q F : ℂ → ℂ) (z : ℂ) := pull q F z / q z - 1

private lemma triangle_gap {u : ℂ} (s : ‖u‖ ≤ 1) :
    ‖u‖ - u.re ≤ 2 * (1 + ‖u‖ - ‖1+u‖) := by
  have t : ‖1+u‖ ≤ 1 + ‖u‖ := by simpa only [norm_one] using norm_add_le (1:ℂ) u
  have b : 1 + ‖u‖ + ‖1+u‖ ≤ 4 := by linarith only [t,s]
  have sq : ‖1+u‖^2 = 1 + ‖u‖^2 + 2*u.re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,one_mul,
      Complex.conj_re,Complex.sq_norm]
  linarith only [sq,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr t)]

/-- Comparison at one point, suitable also for a real rescaling. -/
public lemma relative_defect {c : ℝ} (cp : 0 < c) {q F : ℂ → ℂ} {z : ℂ}
    (nz : c ≤ ‖q z‖) (small : ‖relative q F z‖ ≤ 1) :
    ‖relative q F z‖ - (relative q F z).re ≤ 2/c * difference q F z := by
  have ne := norm_pos_iff.mp (cp.trans_le nz)
  have e : pull q F z = (1 + relative q F z) * q z := by
    rw [relative,add_sub_cancel,div_mul_cancel₀ _ ne]
  have d : pull q F z - q z = relative q F z * q z := by
    rw [e,add_mul,one_mul,add_sub_cancel_left]
  have eq : difference q F z =
      (1 + ‖relative q F z‖ - ‖1 + relative q F z‖) * ‖q z‖ := by
    rw [difference,d,e,norm_mul,norm_mul,sub_mul,add_mul,one_mul]
  rw [div_mul_eq_mul_div,le_div_iff₀ cp,eq,← mul_assoc]
  exact mul_le_mul (triangle_gap small) nz cp.le
    ((sub_nonneg.mpr (Complex.re_le_norm _)).trans (triangle_gap small))

private lemma inner_norm {r : ℝ} {f : ℂ → ℂ} {x y : ℂ}
    (rp : 0 < r) (an : AnalyticOnNhd ℂ f (closedBall y (2*r)))
    (hx : x ∈ closedBall y r) :
    π*r^2 * ‖f x‖ ≤ (∫ z in closedBall y (2*r), ‖f z‖ - (f z).re) +
      π*(2*r)^2 * ‖f y‖ := by
  have full := an.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall _ _)
  have big := full.mono_set ball_subset_closedBall
  have inc : ball x r ⊆ ball y (2*r) :=
    ball_subset_ball' (by linarith only [mem_closedBall.mp hx])
  have sub := setIntegral_mono_set big.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ hz ↦ inc hz)
  have bound := norm_integral_le_integral_norm (μ:=volume.restrict (ball x r)) f
  rw [Surgery.AreaMoments.ball_quadrature rp (an.mono (inc.trans ball_subset_closedBall))
    (big.mono_set inc),norm_smul,Real.norm_of_nonneg (by positivity)] at bound
  apply (bound.trans sub).trans
  have gap : IntegrableOn (fun z ↦ ‖f z‖ - (f z).re) (closedBall y (2*r)) :=
    full.norm.sub full.re
  have higher : (∫ z in ball y (2*r), ‖f z‖ - (f z).re) ≤
      ∫ z in closedBall y (2*r), ‖f z‖ - (f z).re :=
    setIntegral_mono_set gap (Eventually.of_forall fun _ ↦ sub_nonneg.mpr (Complex.re_le_norm _))
      (Eventually.of_forall fun _ hz ↦ ball_subset_closedBall hz)
  have mean : (∫ z in ball y (2*r), (f z).re) = (∫ z in ball y (2*r), f z).re :=
    integral_re big
  have re : IntegrableOn (fun z ↦ (f z).re) (ball y (2*r)) := big.re
  rw [integral_sub big.norm re,mean,Surgery.AreaMoments.ball_quadrature
    (by positivity) (an.mono ball_subset_closedBall) big,Complex.smul_re,smul_eq_mul] at higher
  exact (sub_le_iff_le_add.mp higher).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)))

/-- The defect on the doubled disk and the relative value at its center
bound the relative pullback throughout the inner closed disk. -/
public theorem relative_bound {c r : ℝ} (cp : 0 < c) {q F : ℂ → ℂ} {y : ℂ}
    (rp : 0 < r) (nz : ∀ z ∈ closedBall y (2*r), c ≤ ‖q z‖)
    (small : ∀ z ∈ closedBall y (2*r), ‖relative q F z‖ ≤ 1)
    (an : AnalyticOnNhd ℂ (relative q F) (closedBall y (2*r)))
    (it : IntegrableOn (difference q F) (closedBall y (2*r)))
    {x : ℂ} (hx : x ∈ closedBall y r) :
    ‖relative q F x‖ ≤ 2/(c*(π*r^2)) * (∫ z in closedBall y (2*r), difference q F z) +
      4 * ‖relative q F y‖ := by
  have i := an.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall _ _)
  have gap : IntegrableOn (fun z ↦ ‖relative q F z‖ - (relative q F z).re)
      (closedBall y (2*r)) := i.norm.sub i.re
  have h := setIntegral_mono_on gap (it.const_mul (2/c)) measurableSet_closedBall
    (fun z hz ↦ relative_defect cp (nz z hz) (small z hz))
  rw [integral_const_mul] at h
  have pos : 0 < π*r^2 := by positivity
  apply le_of_mul_le_mul_left _ pos
  refine ((inner_norm rp an hx).trans (add_le_add h le_rfl)).trans_eq ?_
  rw [← div_div,mul_add,← mul_assoc,mul_div_cancel₀ _ pos.ne']
  ring

end
end MandelbrotArea.Periods.Stationary
