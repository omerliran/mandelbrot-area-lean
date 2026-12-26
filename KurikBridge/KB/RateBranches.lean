module

public import KB.RateDefect

/-!
# Integrating the loss on two inverse charts

Each chart is injective on its own. Both can use the whole defect mass
of the observation window, so no disjointness of the two images is needed.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric MLC MLC.Quad
open scoped Topology Real Classical

namespace MandelbrotArea.Kurik.Rate

/-- Change of variables for a real density under an injective holomorphic chart. -/
theorem integral_chart_density {D : ℂ → ℝ} (hD : Integrable D)
    {B : Set ℂ} (hB : IsOpen B) {I : ℂ → ℂ}
    (hI : DifferentiableOn ℂ I B) (hi : InjOn I B) :
    IntegrableOn (fun z => D (I z) * ‖deriv I z‖ ^ 2) B ∧
    (∫ z in B, D (I z) * ‖deriv I z‖ ^ 2) = ∫ w in I '' B, D w := by
  have hf : ∀ z ∈ B, HasFDerivWithinAt I
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv I z)).restrictScalars ℝ) B z :=
    fun z hz => (((hI.differentiableAt (hB.mem_nhds hz)).hasDerivAt.hasFDerivAt).restrictScalars
      ℝ).hasFDerivWithinAt
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    hB.measurableSet hf hi D).mp hD.integrableOn
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume hB.measurableSet hf hi D
  simpa only [Cyl.abs_det_smulRight, smul_eq_mul, mul_comm] using And.intro h e.symm

private lemma measurable_pull_on {Q : ℂ → ℂ} (hQ : Measurable Q)
    {B : Set ℂ} (hB : IsOpen B) {I : ℂ → ℂ} (hI : DifferentiableOn ℂ I B) :
    AEMeasurable (pull I Q) (volume.restrict B) := by
  have hi := hI.continuousOn.aemeasurable (μ := volume) hB.measurableSet
  exact (hQ.comp_aemeasurable hi).mul ((measurable_deriv I).pow_const 2).aemeasurable

/-- Integrate a pointwise comparison on the common parameter domain.
The observation window can be any set containing both chart images. -/
theorem integral_triangleLoss_le {Q : ℂ → ℂ} (hQ : Measurable Q)
    {D : ℂ → ℝ} (hiD : Integrable D) (hnD : ∀ z, 0 ≤ D z)
    {B W : Set ℂ} (hB : IsOpen B) {I J : ℂ → ℂ}
    (hI : DifferentiableOn ℂ I B) (hJ : DifferentiableOn ℂ J B)
    (hi : InjOn I B) (hj : InjOn J B) (hIW : MapsTo I B W) (hJW : MapsTo J B W)
    (hle : ∀ z ∈ B, triangleLoss (pull I Q z) (pull J Q z) ≤
      D (I z) * ‖deriv I z‖ ^ 2 + D (J z) * ‖deriv J z‖ ^ 2) :
    IntegrableOn (fun z => triangleLoss (pull I Q z) (pull J Q z)) B ∧
    (∫ z in B, triangleLoss (pull I Q z) (pull J Q z)) ≤ 2 * ∫ z in W, D z := by
  obtain ⟨iI, eI⟩ := integral_chart_density hiD hB hI hi
  obtain ⟨iJ, eJ⟩ := integral_chart_density hiD hB hJ hj
  have hsum : IntegrableOn (fun z =>
      D (I z) * ‖deriv I z‖ ^ 2 + D (J z) * ‖deriv J z‖ ^ 2) B := iI.add iJ
  have mI := measurable_pull_on hQ hB hI
  have mJ := measurable_pull_on hQ hB hJ
  have hL : IntegrableOn (fun z => triangleLoss (pull I Q z) (pull J Q z)) B := by
    refine hsum.mono' ((mI.norm.add mJ.norm).sub (mI.add mJ).norm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hB.measurableSet] with z hz
    change ‖triangleLoss (pull I Q z) (pull J Q z)‖ ≤ _
    rw [Real.norm_of_nonneg (triangleLoss_nonneg _ _)]
    exact hle z hz
  refine ⟨hL, (setIntegral_mono_on hL hsum hB.measurableSet hle).trans ?_⟩
  rw [integral_add iI iJ, eI, eJ, two_mul]
  have hn : 0 ≤ᵐ[volume.restrict W] D := Eventually.of_forall hnD
  exact add_le_add
    (setIntegral_mono_set hiD.integrableOn hn (Eventually.of_forall fun _ h => hIW.image_subset h))
    (setIntegral_mono_set hiD.integrableOn hn (Eventually.of_forall fun _ h => hJW.image_subset h))

/-- Integral comparison at any intermediate time, on any open parameter
domain. The two target maps may have an arbitrary common parametrization. -/
theorem IsPushDefect.integral_loss_le {c : ℂ} {Q : ℂ → ℂ} {n t : ℕ} {D : ℂ → ℝ}
    (hD : IsPushDefect c Q n D) (hQ : Measurable Q) (ht : t ≤ n)
    {B W : Set ℂ} (hB : IsOpen B) {I J : ℂ → ℂ}
    (hI : DifferentiableOn ℂ I B) (hJ : DifferentiableOn ℂ J B)
    (hi : InjOn I B) (hj : InjOn J B) (hIW : MapsTo I B W) (hJW : MapsTo J B W)
    (he : ∀ z ∈ B, (f c)^[t] (I z) = (f c)^[t] (J z)) :
    IntegrableOn (fun z => triangleLoss (pull I Q z) (pull J Q z)) B ∧
    (∫ z in B, triangleLoss (pull I Q z) (pull J Q z)) ≤ 2 * ∫ z in W, D z := by
  refine integral_triangleLoss_le hQ hD.integrable hD.nonneg hB hI hJ hi hj hIW hJW ?_
  intro z hz
  have hn := hB.mem_nhds hz
  exact hD.loss_le_branches ht (hI.differentiableAt hn) (hJ.differentiableAt hn)
    (Filter.eventually_of_mem hn he)

/-- Simultaneous multiplication of the two contributions removes the
phase of the factor, leaving only its norm. -/
lemma triangleLoss_mul (k x y : ℂ) :
    triangleLoss (k * x) (k * y) = ‖k‖ * triangleLoss x y := by
  unfold triangleLoss
  rw [← mul_add, norm_mul, norm_mul, norm_mul, mul_sub, mul_add]

lemma triangleLoss_div (k x y : ℂ) :
    triangleLoss (x / k) (y / k) = triangleLoss x y / ‖k‖ := by
  unfold triangleLoss
  rw [← add_div, norm_div, norm_div, norm_div, sub_div, add_div]

private lemma affine_loss {q r d e g a : ℂ} {s t : ℝ} (hd : d ≠ 0) (ha : a ≠ 0)
    (h : triangleLoss (q * (d * e) ^ 2) (r * (d * g) ^ 2) ≤
      s * ‖d * e‖ ^ 2 + t * ‖d * g‖ ^ 2) :
    triangleLoss (q / a * e ^ 2) (r / a * g ^ 2) ≤
      s / ‖a‖ * ‖e‖ ^ 2 + t / ‖a‖ * ‖g‖ ^ 2 := by
  have hq (x y : ℂ) : a * d ^ 2 * (x / a * y ^ 2) = x * (d * y) ^ 2 := by
    field_simp
  have hp := norm_pos_iff.mpr (mul_ne_zero ha (pow_ne_zero 2 hd))
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← triangleLoss_mul, hq, hq]
  refine h.trans_eq ?_
  have hn := norm_ne_zero_iff.mpr ha
  simp only [norm_mul, norm_pow]
  field_simp

private lemma integrable_affine_density {D : ℂ → ℝ} (hD : Integrable D)
    (p : ℂ) {d : ℂ} (hd : d ≠ 0) : Integrable (fun z => D (p + d * z)) := by
  let A : ℂ → ℂ := fun z => p + d * z
  have hf (z : ℂ) : HasDerivAt A d z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul d).const_add p
  have hj : InjOn A univ := fun _ _ _ _ h => mul_left_cancel₀ hd (add_left_cancel h)
  have he : deriv A = fun _ => d := funext fun z => (hf z).deriv
  have hi := (integral_chart_density hD isOpen_univ
    (fun z _ => (hf z).differentiableAt.differentiableWithinAt) hj).1
  rw [integrableOn_univ, he] at hi
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have hi' := hi.div_const (‖d‖ ^ 2)
  have hcancel : (fun z => D (A z) * ‖d‖ ^ 2 / ‖d‖ ^ 2) = fun z => D (A z) :=
    funext fun _ => mul_div_cancel_right₀ _ hn
  rw [hcancel] at hi'
  exact hi'

/-- In observer coordinates the normalization of the differential can be
complex. The defect is divided by the norm of that normalization. Both
spatial Jacobians have canceled before integration. -/
theorem IsPushDefect.integral_loss_le_affine {c : ℂ} {Q : ℂ → ℂ} {n t : ℕ} {D : ℂ → ℝ}
    (hD : IsPushDefect c Q n D) (hQ : Measurable Q) (ht : t ≤ n)
    (p : ℂ) {d a : ℂ} (hd : d ≠ 0) (ha : a ≠ 0)
    {B W : Set ℂ} (hB : IsOpen B) {I J : ℂ → ℂ}
    (hI : DifferentiableOn ℂ I B) (hJ : DifferentiableOn ℂ J B)
    (hi : InjOn I B) (hj : InjOn J B) (hIW : MapsTo I B W) (hJW : MapsTo J B W)
    (he : ∀ z ∈ B, (f c)^[t] (p + d * I z) = (f c)^[t] (p + d * J z)) :
    let q := fun w => Q (p + d * w) / a
    IntegrableOn (fun z => triangleLoss (pull I q z) (pull J q z)) B ∧
    (∫ z in B, triangleLoss (pull I q z) (pull J q z)) ≤ 2 * ∫ z in W, D (p + d * z) / ‖a‖ := by
  have hm : Measurable (fun w => Q (p + d * w) / a) := by fun_prop
  have hf := (integrable_affine_density hD.integrable p hd).div_const ‖a‖
  refine integral_triangleLoss_le hm hf
    (fun _ => div_nonneg (hD.nonneg _) (norm_nonneg _)) hB hI hJ hi hj hIW hJW ?_
  intro z hz
  have hn := hB.mem_nhds hz
  have hI' := ((hI.differentiableAt hn).hasDerivAt.const_mul d).const_add p
  have hJ' := ((hJ.differentiableAt hn).hasDerivAt.const_mul d).const_add p
  have h := hD.loss_le_branches ht hI'.differentiableAt hJ'.differentiableAt
    (Filter.eventually_of_mem hn he)
  unfold pull at h
  rw [hI'.deriv, hJ'.deriv] at h
  exact affine_loss hd ha h

end MandelbrotArea.Kurik.Rate
