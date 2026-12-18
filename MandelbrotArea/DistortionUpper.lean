module

public import MandelbrotArea.DistortionEnergy
import Mathlib.Algebra.QuadraticDiscriminant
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
# Cauchy–Schwarz with a possibly vanishing Jacobian
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

private lemma quadratic (h : 0 ≤ p) (k : 0 ≤ q) (l : s ^ 2 ≤ p * q) (u : ℝ) :
    0 ≤ p * (u*u) + (-2*s) * u + q := by
  rcases h.eq_or_lt with h|h
  · subst p
    have hs : s = 0 := by nlinarith
    simpa [hs]
  apply nonneg_of_mul_nonneg_right _ h
  nlinarith only [l,sq_nonneg (p*u-s)]

public theorem integral_product_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {l m w : X → ℝ}
    (il : Integrable l μ) (im : Integrable m μ)
    (mw : AEStronglyMeasurable w μ)
    (nl : 0 ≤ᵐ[μ] l) (nm : 0 ≤ᵐ[μ] m) (nw : 0 ≤ᵐ[μ] w)
    (e : ∀ᵐ x ∂μ, w x ^ 2 ≤ l x * m x) :
    Integrable w μ ∧ (∫ x, w x ∂μ)^2 ≤ (∫ x, l x ∂μ) * (∫ x, m x ∂μ) := by
  have iw : Integrable w μ := by
    apply (il.add im).mono' mw
    filter_upwards [e,nl,nm,nw] with x he hl hm hw
    change 0 ≤ l x at hl
    change 0 ≤ m x at hm
    change 0 ≤ w x at hw
    rw [Real.norm_eq_abs,abs_of_nonneg hw,Pi.add_apply]
    linarith only [quadratic hl hm he 1,hw]
  refine ⟨iw,?_⟩
  have h : ∀ t : ℝ, 0 ≤ (∫ x, l x ∂μ)*(t*t) +
      (-2*(∫ x, w x ∂μ))*t + (∫ x, m x ∂μ) := by
    intro t
    have eq : 0 ≤ ∫ x, (l x * (t*t) + -2*w x*t) + m x ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [e,nl,nm] with x he hl hm
      exact quadratic hl hm he t
    have it := (iw.const_mul (-2)).mul_const t
    have both : Integrable (fun x ↦ l x * (t*t) + -2*w x*t) μ :=
      (il.mul_const (t*t)).add it
    rwa [integral_add both im,integral_add (il.mul_const (t*t)) it,
      integral_mul_const,integral_mul_const,integral_const_mul] at eq
  have k := discrim_le_zero h
  unfold discrim at k
  nlinarith only [k]

@[expose] public def density (h : ℂ ≃ₜ ℂ) (a : ℂ) (b d : ℝ) (z : ℂ) :=
  weight a b d (h z) * speed h z

public lemma density_measurable (h : ℂ ≃ₜ ℂ) (a : ℂ) (b d : ℝ) :
    Measurable (density h a b d) :=
  ((weight_measurable ..).comp h.measurable).mul (measurable_fderiv ℝ h).norm

public lemma density_nonneg (h : ℂ ≃ₜ ℂ) (a : ℂ) (b d : ℝ) (z : ℂ) :
    0 ≤ density h a b d z :=
  mul_nonneg (weight_nonneg ..) (norm_nonneg _)

public lemma Regular.area_ineq (H : Regular h r κ) (ig : Integrable g)
    (ng : ∀ z, 0 ≤ g z) :
    IntegrableOn (fun z ↦ jac h z * g (h z)) (band r) ∧
    (∫ z in band r, jac h z * g (h z)) ≤ ∫ w, g w := by
  let S := band r ∩ {z | DifferentiableAt ℝ h z}
  have m : MeasurableSet S := (band_measurable r).inter (measurableSet_of_differentiableAt ℝ h)
  have e : band r =ᵐ[volume] S := by
    filter_upwards [(ae_restrict_iff' (band_measurable r)).mp H.diff] with z hz
    exact propext ⟨fun t ↦ ⟨t,hz t⟩,fun t ↦ t.1⟩
  have a : ∀ z ∈ S, HasFDerivWithinAt h (fderiv ℝ h z) S z :=
    fun z t ↦ t.2.hasFDerivAt.hasFDerivWithinAt
  unfold IntegrableOn
  rw [Measure.restrict_congr_set e]
  constructor
  · exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m a
      h.injective.injOn g).mp ig.integrableOn
  · exact (integral_image_eq_integral_abs_det_fderiv_smul volume m a
      h.injective.injOn g).symm.le.trans
      (setIntegral_le_integral ig (Eventually.of_forall ng))

/-- The upper bound for the integral of the pulled back length density.
Both integrability and the estimate follow from the distortion inequality. -/
public theorem Regular.upper (H : Regular h r κ) (a : ℂ) (hb : 0 < b) (bd : b ≤ d) :
    IntegrableOn (density h a b d) (band r) ∧
    (∫ z in band r, density h a b d z) ^ 2 ≤
      (∫ z in band r, κ z) * (2 * π * Real.log (d/b)) := by
  obtain ⟨ig,eg⟩ := H.area_ineq (weight_integrable a hb d) (fun _ ↦ sq_nonneg _)
  rw [weight_energy a hb bd] at eg
  have n : ∀ᵐ z ∂volume.restrict (band r), 0 ≤ jac h z * weight a b d (h z) ^ 2 :=
    Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have e : ∀ᵐ z ∂volume.restrict (band r),
      density h a b d z ^ 2 ≤ κ z * (jac h z * weight a b d (h z) ^ 2) := by
    filter_upwards [H.distortion] with z hz
    rw [density,mul_pow,← mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  obtain ⟨i,t⟩ := integral_product_bound H.cost ig
    (density_measurable h a b d).aestronglyMeasurable H.nonneg n
    (Eventually.of_forall (density_nonneg h a b d)) e
  exact ⟨i,t.trans (mul_le_mul_of_nonneg_left eg (integral_nonneg_of_ae H.nonneg))⟩

end
end MandelbrotArea.Periods.Distortion
