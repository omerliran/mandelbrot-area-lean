module

public import MandelbrotArea.PushPole
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A displacement of a simple pole outside two displacement lengths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

public lemma inv_integrable (a b : ℂ) (R : ℝ) :
    IntegrableOn (fun z ↦ (z-a)⁻¹) (ball b R) := by
  refine (integrable_norm_iff (show AEStronglyMeasurable (fun z ↦ (z-a)⁻¹)
    (volume.restrict (ball b R)) from (by fun_prop : Measurable _).aestronglyMeasurable)).mp ?_
  simp only [norm_inv]
  exact pole_integrable a b R

public lemma diff_integrable (a : ℂ) (R : ℝ) :
    IntegrableOn (fun z ↦ ‖z⁻¹-(z-a)⁻¹‖) (ball 0 R) := by
  have b : IntegrableOn (fun z : ℂ ↦ z⁻¹) (ball 0 R) := by simpa using inv_integrable 0 0 R
  exact (b.sub (inv_integrable a 0 R)).norm

public lemma double_integrable (p : 0 < r) (R : ℝ) :
    IntegrableOn (fun z : ℂ ↦ (‖z‖^2)⁻¹) (ball 0 R \ ball 0 r) := by
  have k : IsCompact (closedBall (0:ℂ) R \ ball 0 r) := (isCompact_closedBall _ _).diff isOpen_ball
  have u : ContinuousOn (fun z : ℂ ↦ (‖z‖^2)⁻¹) (closedBall 0 R \ ball 0 r) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro z m
    have v : r ≤ ‖z‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr m.2)
    exact (sq_pos_of_pos (p.trans_le v)).ne'
  exact (u.integrableOn_compact k).mono_set (sdiff_subset_sdiff_left ball_subset_closedBall)

public lemma annulus_point (p : 0 < ‖a‖) (k : 2 * ‖a‖ ≤ ‖z‖) :
    ‖z⁻¹-(z-a)⁻¹‖ ≤ 2 * ‖a‖ * (‖z‖^2)⁻¹ := by
  have x : 0 < ‖z‖ := by linarith
  have t : ‖z‖ ≤ 2*‖z-a‖ := by linarith [norm_sub_norm_le z a]
  have v : 0 < ‖z-a‖ := by linarith
  have e : z⁻¹ - (z-a)⁻¹ = -a/(z*(z-a)) := by
    have := norm_pos_iff.mp x
    have := norm_pos_iff.mp v
    field_simp
    ring
  rw [e,norm_div,norm_mul,norm_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left t (mul_pos p x).le]

public theorem annulus (p : 0 < ‖a‖) (l : 2 * ‖a‖ ≤ R) :
    (∫ z in ball 0 R \ ball 0 (2 * ‖a‖), ‖z⁻¹ - (z-a)⁻¹‖) ≤
      2 * ‖a‖ * (2*π * Real.log (R/(2*‖a‖))) := by
  have g : 0 < 2*‖a‖ := by positivity
  rw [← double_mass g l,← integral_const_mul]
  apply setIntegral_mono_on ((diff_integrable a R).mono_set sdiff_subset)
    ((double_integrable g R).const_mul _) (measurableSet_ball.diff measurableSet_ball)
  exact fun _ m ↦ annulus_point p (le_of_not_gt (mt mem_ball_zero_iff.mpr m.2))

end
end MandelbrotArea.Periods.Pushforward
