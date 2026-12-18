module

public import MandelbrotArea.PushInverseBand
public import MandelbrotArea.PushExit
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

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The area cost of testing inside a disk that escapes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm
namespace Nearby

public lemma affine_integral (p : 0 < r) (y : ℂ) (F : ℂ → ℂ) :
    (∫ z in localize y r '' band, ‖F z‖) = r^2 * ∫ z in band, ‖F (localize y r z)‖ := by
  have d (z : ℂ) : HasDerivAt (localize y r) (r:ℂ) z := by
    unfold localize
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (r:ℂ)).const_add y
  have f : ∀ z ∈ band, HasFDerivWithinAt (localize y r) (fderiv ℝ (localize y r) z) band z :=
    fun z _ ↦ ((d z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have k : InjOn (localize y r) band := fun _ _ _ _ e ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') (add_left_cancel e)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume band_measurable f k]
  simp only [Complex.fderiv_det (d _).differentiableAt,abs_sq,smul_eq_mul,(d _).deriv,
    Complex.norm_real,Real.norm_of_nonneg p.le,integral_const_mul]

public lemma on_band (p : 0 < r) (q : ∀ i < n, 4*r < dist (X i) y) (D : ℕ → ℂ) (k : ℕ) :
    7*π*(3*r)^k * r^2 * ‖sample (test y k) n X D‖ ≤
      ∫ z in localize y r '' band, ‖poles n X D z‖ := by
  let G := transform y r k (poles n X D)
  let f (i : ℕ) (z : ℂ) := D i/(localize y r z-X i)
  have g (i) (m : i ∈ Finset.range n) : ContinuousOn (f i) closedBand := by
    have b := term_continuous p (q i (Finset.mem_range.mp m)) (D i) 0
    unfold transform at b
    simpa only [f,pow_zero,div_one] using b
  have t : ContinuousOn (fun z ↦ poles n X D (localize y r z)) closedBand :=
    continuousOn_finsetSum _ g
  have a : IntegrableOn (fun z ↦ ‖poles n X D (localize y r z)‖) band :=
    ((t.integrableOn_compact closedBand_compact).mono_set band_closure).norm
  have b := norm_integral_le_integral_norm (μ:=volume.restrict band) G
  unfold G at b
  rw [band_average p q,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 7*π),norm_mul,
    norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le] at b
  have d : 3^k * (∫ z in band, ‖G z‖) ≤ ∫ z in band, ‖poles n X D (localize y r z)‖ := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) a
    filter_upwards [ae_restrict_mem band_measurable] with z m
    have v : 3 < ‖z‖ := m.1
    have w : 0 < ‖z‖ := by linarith
    simp only [G,transform,norm_div,norm_pow,← mul_div_assoc]
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) v.le _) (norm_nonneg _)
  rw [affine_integral p]
  have e := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 3^k)
  have j := mul_le_mul_of_nonneg_left (e.trans d) (sq_nonneg r)
  rw [mul_pow]
  linarith only [j]

end Nearby

end
end MandelbrotArea.Periods.Pushforward
