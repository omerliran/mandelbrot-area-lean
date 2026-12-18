module

public import MandelbrotArea.PushAnnulus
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
# An explicit logarithmic modulus for translating a simple pole
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

@[expose] public def penalty (t : ℝ) := t * (2+Real.log (4/t))

public lemma near_diff (a : ℂ) (p : 0 < r) :
    (∫ z in ball (0:ℂ) r, ‖z⁻¹-(z-a)⁻¹‖) ≤ 4*π*r := by
  have k : (∫ z in ball (0:ℂ) r, ‖z⁻¹-(z-a)⁻¹‖) ≤
      ∫ z in ball 0 r, ‖z‖⁻¹ + ‖z-a‖⁻¹ := by
    apply setIntegral_mono_on (diff_integrable a r) ((pole_integrable₀ r).add
      (pole_integrable a 0 r)) measurableSet_ball
    intro z _
    simpa using norm_sub_le z⁻¹ (z-a)⁻¹
  rw [integral_add (pole_integrable₀ r) (pole_integrable a 0 r),pole_mass₀ p.le] at k
  linarith [pole_max a 0 p]

public theorem shift_cost (a : ℂ) (l : ‖a‖ ≤ 4) :
    (∫ z in ball (0:ℂ) 8, ‖z⁻¹-(z-a)⁻¹‖) ≤ 4*π*penalty ‖a‖ := by
  rcases (norm_nonneg a).eq_or_lt with k|k
  · obtain rfl := norm_eq_zero.mp k.symm
    simp [penalty]
  have p : 2*‖a‖ ≤ 8 := by linarith
  have w := annulus k p
  rw [setIntegral_sdiff measurableSet_ball (diff_integrable a 8) (ball_subset_ball p),
    show 8/(2*‖a‖) = 4/‖a‖ by field_simp; ring] at w
  unfold penalty
  linarith only [w,near_diff a (by positivity : 0 < 2*‖a‖)]

public theorem shift_pair (u : ‖a‖ ≤ 2) (v : ‖b‖ ≤ 2) :
    (∫ z in ball (0:ℂ) 4, ‖(z-a)⁻¹-(z-b)⁻¹‖) ≤ 4*π*penalty ‖b-a‖ := by
  let f := fun z : ℂ ↦ ‖z⁻¹-(z-(b-a))⁻¹‖
  have t : ball (0:ℂ) 4 ⊆ ball a 8 := by
    intro z m
    rw [mem_ball,dist_eq_norm]
    exact (norm_sub_le z a).trans_lt (by linarith [mem_ball_zero_iff.mp m])
  have e : (fun z ↦ ‖(z-a)⁻¹-(z-b)⁻¹‖) = fun z ↦ f (z-a) := by
    ext z
    unfold f
    rw [sub_sub_sub_cancel_right]
  rw [e]
  refine (setIntegral_mono_set (shift_integrable a (diff_integrable (b-a) 8))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ h ↦ t h)).trans ?_
  rw [shifted a 8 f]
  exact shift_cost _ ((norm_sub_le b a).trans (by linarith))

end
end MandelbrotArea.Periods.Pushforward
