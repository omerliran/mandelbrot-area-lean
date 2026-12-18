module

public import MandelbrotArea.PushTranslate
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounds for a simple pole on any disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

public lemma ae_different (a : ℂ) : ∀ᵐ z : ℂ ∂volume, z ≠ a := by
  rw [ae_iff]
  simp

/-- Among disks of fixed radius, centering one at the pole gives
the largest possible integral. -/
public lemma pole_max (a b : ℂ) (p : 0 < r) :
    (∫ z in ball b r, ‖z-a‖⁻¹) ≤ 2*π*r := by
  let f (z : ℂ) := ‖z-a‖⁻¹ - r⁻¹
  have t (c : ℂ) : IntegrableOn (fun _ ↦ r⁻¹) (ball c r) :=
    integrableOn_const measure_ball_lt_top.ne
  have k (c : ℂ) : IntegrableOn f (ball c r) := (pole_integrable a c r).sub (t c)
  have v : (ball b r).indicator f ≤ᵐ[volume] (ball a r).indicator f := by
    filter_upwards [ae_different a] with z l
    have x := norm_pos_iff.mpr (sub_ne_zero.mpr l)
    by_cases e : z ∈ ball a r
    · have w : 0 ≤ f z := sub_nonneg.mpr ((inv_le_inv₀ p x).mpr
        (by rw [← dist_eq_norm]; exact (mem_ball.mp e).le))
      by_cases y : z ∈ ball b r <;> simp [e,y,w]
    · have w : f z ≤ 0 := sub_nonpos.mpr ((inv_le_inv₀ x p).mpr
        (by rw [← dist_eq_norm]; exact le_of_not_gt (mt mem_ball.mpr e)))
      by_cases y : z ∈ ball b r <;> simp [e,y,w]
  have y := integral_mono_ae ((k b).integrable_indicator measurableSet_ball)
    ((k a).integrable_indicator measurableSet_ball) v
  rw [integral_indicator measurableSet_ball,integral_indicator measurableSet_ball] at y
  unfold f at y
  rw [integral_sub (pole_integrable a b r) (t b),integral_sub (pole_integrable a a r) (t a),
    setIntegral_const,setIntegral_const,Univalent.Cut.ball_area _ p.le,
    Univalent.Cut.ball_area _ p.le,pole_mass a p.le] at y
  exact (sub_le_sub_iff_right _).mp y

/-- A bound at order r² when weighted by distance to the pole. -/
public lemma pole_local (a : ℂ) (p : 0 < r) :
    ‖a‖ * (∫ z in ball 0 r, ‖z-a‖⁻¹) ≤ 3*π*r^2 := by
  have m := pole_integrable a 0 r
  have u : IntegrableOn (fun _ ↦ (1:ℝ)) (ball (0:ℂ) r) :=
    integrableOn_const measure_ball_lt_top.ne
  have v : (∫ z in ball 0 r, ‖a‖ * ‖z-a‖⁻¹) ≤ ∫ z in ball 0 r, 1 + r * ‖z-a‖⁻¹ := by
    apply setIntegral_mono_on (m.const_mul _) (u.add (m.const_mul _)) measurableSet_ball
    intro z h
    by_cases e : z = a
    · simp [e]
    have d := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    rw [Pi.add_apply,← div_eq_mul_inv,← div_eq_mul_inv,← sub_le_iff_le_add,← sub_div,div_le_one d]
    linarith only [mem_ball_zero_iff.mp h,norm_sub_norm_le a z,norm_sub_rev z a]
  rw [integral_const_mul,integral_add u (m.const_mul _),setIntegral_const,
    Univalent.Cut.ball_area _ p.le,smul_eq_mul,integral_const_mul] at v
  linarith only [v,mul_le_mul_of_nonneg_left (pole_max a 0 p) p.le]

end
end MandelbrotArea.Periods.Pushforward
