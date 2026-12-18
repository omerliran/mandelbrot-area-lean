module

public import MandelbrotArea.QuadRatioDefect
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The log ratio controls the total defect of two endpoint marks
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Ratio
open Punctures Prefix
public lemma cost (p : a ≠ 0) (q : u ≠ 0) (l : 40*‖u‖ ≤ ‖a‖) :
    (∫ z in ball 0 4, ‖drop a z-drop u z‖) ≤ 66*π*Real.log (‖a‖/‖u‖) := by
  let T := max 4 (2*‖a‖)
  have v := norm_pos_iff.mpr p
  have y := norm_pos_iff.mpr q
  have j : 0 < 2*‖a‖ := by positivity
  have k : 2*‖a‖ ≤ T := le_max_right _ _
  have r : IntegrableOn (fun z ↦ ‖drop a z-drop u z‖) (ball 0 T) := ((integrable a T).sub (integrable u T)).norm
  have g : (∫ z in ball 0 T \ ball 0 (2*‖a‖), ‖drop a z-drop u z‖) ≤
      ∫ z : ℂ in ball 0 T \ ball 0 (2*‖a‖), 4*‖a‖*(‖z‖^3)⁻¹ := by
    apply setIntegral_mono_on (r.mono_set sdiff_subset)
      ((Pushforward.triple_integrable j T).const_mul _) (measurableSet_ball.diff measurableSet_ball)
    intro z m
    exact far p q (by linarith only [y,l]) (le_of_not_gt (mt mem_ball_zero_iff.mpr m.2))
  have e : (∫ z in ball 0 (2*‖a‖), ‖drop a z-drop u z‖) ≤
      ∫ z in ball 0 (2*‖a‖), ‖drop a z‖+‖drop u z‖ := by
    apply setIntegral_mono_on (r.mono_set (ball_subset_ball k))
      ((integrable _ _).norm.add (integrable _ _).norm) measurableSet_ball
    exact fun z _ ↦ norm_sub_le _ _
  rw [integral_add (integrable _ _).norm (integrable _ _).norm] at e
  rw [setIntegral_sdiff measurableSet_ball r (ball_subset_ball k),integral_const_mul] at g
  have b := g.trans (mul_le_mul_of_nonneg_left (Pushforward.triple_mass j k) (by positivity))
  rw [show 4*‖a‖*(2*π/(2*‖a‖)) = 4*π by field_simp] at b
  have z := near p (le_refl (2*‖a‖))
  have w := near q (by linarith only [y,l] : 2*‖u‖ ≤ 2*‖a‖)
  rw [div_self j.ne',Real.log_one] at z
  rw [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)] at w
  have t : 1 ≤ Real.log (‖a‖/‖u‖) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr ((le_div_iff₀ y).mpr
      (by linarith only [l,y,mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le y.le]))
  have sub : ball (0:ℂ) 4 ⊆ ball 0 T := ball_subset_ball (le_max_left _ _)
  refine (setIntegral_mono_set r (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ m ↦ sub m)).trans ?_
  linarith only [w,z,e,b,mul_le_mul_of_nonneg_left t Real.pi_pos.le,Real.pi_pos]

end Ratio

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
