module

public import MandelbrotArea.DistortionReach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Integrated distortion controls the normalized distance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

/-- Coefficient of the accumulated distortion in the logarithmic area
comparison. Radii in the normalization are $r/2,r,2,4$. -/
@[expose] public def rate (r : ℝ) := 4 * π * (1 + 1/π)^2 / r^2

public lemma rate_pos (hr : 0 < r) : 0 < rate r := by unfold rate; positivity

private lemma log_bound (hr : 0 < r) (hl : 0 < L)
    (up : A^2 ≤ M * (2 * π * L)) (lo : r * L ≤ (1 + 1/π) * A) :
    2*L ≤ rate r * M := by
  have t : (r * L)^2 ≤ (1 + 1/π)^2 * (M * (2 * π * L)) := by
    refine (pow_le_pow_left₀ (mul_pos hr hl).le lo 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left up (sq_nonneg _)
  unfold rate
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hr)]
  apply le_of_mul_le_mul_right _ hl
  linarith only [t]

public theorem Regular.radius (H : Regular h r κ) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : ‖x‖ ≤ 2) :
    ∃ b : ℝ, 0 < b ∧ ball (h 0) b ⊆ h '' ball 0 r ∧
      dist (h 0) (h x)^2 ≤ Real.exp (rate r * ∫ z in band r, κ z) * b^2 := by
  obtain ⟨b,hb,sub,small⟩ := reach h hr
  have nn : 0 ≤ ∫ z in band r, κ z := integral_nonneg_of_ae H.nonneg
  refine ⟨b,hb,sub,?_⟩
  rcases le_or_gt (dist (h 0) (h x)) b with e|e
  · exact (pow_le_pow_left₀ dist_nonneg e 2).trans (le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_exp (mul_nonneg (rate_pos hr).le nn)))
  have hl := Real.log_pos ((one_lt_div hb).mpr e)
  have k := log_bound hr hl (H.upper (h 0) hb e.le).2 (H.lower hr hr' hx hb e.le small)
  have l := Real.exp_monotone k
  rw [two_mul,Real.exp_add,Real.exp_log (div_pos (hb.trans e) hb),← pow_two,div_pow] at l
  exact (div_le_iff₀ (sq_pos_of_pos hb)).mp l

public lemma ball_area (a : ℂ) (hb : 0 ≤ b) : volume.real (ball a b) = b^2 * π := by
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hb,ENNReal.coe_toReal,NNReal.coe_real_pi]

/-- Area comparison for an arbitrary finite-area set containing the chart
of the inner disk. No orientation or null-set preservation is assumed. -/
public theorem Regular.area (H : Regular h r κ) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : ‖x‖ ≤ 2) (sub : MapsTo h (ball 0 r) U) (fin : volume U ≠ ∞) :
    dist (h x) (h 0)^2 * π ≤ Real.exp (rate r * ∫ z in band r, κ z) * volume.real U := by
  obtain ⟨b,hb,l,k⟩ := H.radius hr hr' hx
  have low := measureReal_mono (l.trans sub.image_subset) fin
  rw [ball_area _ hb.le] at low
  rw [dist_comm]
  refine (mul_le_mul_of_nonneg_right k Real.pi_pos.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left low (Real.exp_pos _).le

end
end MandelbrotArea.Periods.Distortion
