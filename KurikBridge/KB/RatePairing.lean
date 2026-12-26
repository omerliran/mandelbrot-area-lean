module

public import KB.RateBase
public import NoWanderingDomains.QC.MRMT.NeumannSeries.CauchyTransform
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# A uniform estimate for pairing simple poles with a finite motion

A translated velocity assignment extends to a compactly supported Lipschitz map by
prescribing zero sufficiently far out and extending its two real coordinates.
Convolution preserves the Lipschitz bound. Cauchy–Pompeiu on these smooth test maps
pairs the motion with the area kernel, with no dependence on the number of poles.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric Complex NoWanderingDomains
open scoped Topology Real Classical NNReal Convolution

namespace MandelbrotArea.Kurik.Rate

variable {ι : Type} [Fintype ι]

private lemma extendComplex {K : ℝ≥0} {s : Set ℂ} {f : ℂ → ℂ}
    (h : LipschitzOnWith K f s) :
    ∃ g : ℂ → ℂ, LipschitzWith (K + K) g ∧ EqOn f g s := by
  have hre : LipschitzOnWith K (fun z => (f z).re) s := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr ?_
    intro x hx y hy
    rw [Real.norm_eq_abs, ← sub_re]
    exact (abs_re_le_norm _).trans (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
  have him : LipschitzOnWith K (fun z => (f z).im) s := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr ?_
    intro x hx y hy
    rw [Real.norm_eq_abs, ← sub_im]
    exact (abs_im_le_norm _).trans (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
  obtain ⟨r, hr, er⟩ := hre.extend_real
  obtain ⟨u, hu, eu⟩ := him.extend_real
  refine ⟨fun z => ⟨r z, u z⟩, ?_, fun _ hx => Complex.ext (er hx) (eu hx)⟩
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y =>
    (norm_le_abs_re_add_abs_im _).trans ?_
  rw [NNReal.coe_add, add_mul]
  have h₀ := lipschitzWith_iff_norm_sub_le.mp hr x y
  have h₁ := lipschitzWith_iff_norm_sub_le.mp hu x y
  rw [Real.norm_eq_abs] at h₀ h₁
  exact add_le_add h₀ h₁

private lemma compactVelocity {K : ℝ≥0} {b V : ι → ℂ} (hb : Injective b)
    (hv : ∀ i j, ‖V i - V j‖ ≤ (K : ℝ) * ‖b i - b j‖) (i₀ : ι) :
    ∃ g : ℂ → ℂ, LipschitzWith (K + K) g ∧ HasCompactSupport g ∧
      ∀ i, g (b i) = V i - V i₀ := by
  let R := ∑ i, (‖b i‖ + ‖b i - b i₀‖)
  have bound (i : ι) : ‖b i‖ + ‖b i - b i₀‖ ≤ R :=
    Finset.single_le_sum (f := fun j => ‖b j‖ + ‖b j - b i₀‖)
      (fun j _ => by positivity) (Finset.mem_univ i)
  let f : ℂ → ℂ := Function.extend b (fun i => V i - V i₀) (fun _ => 0)
  have mark (i : ι) : f (b i) = V i - V i₀ := hb.extend_apply _ _ i
  have far {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) R) : f z = 0 := by
    refine Function.extend_apply' _ _ z ?_
    rintro ⟨i, rfl⟩
    exact hz (mem_closedBall_zero_iff.mpr
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (bound i)))
  have cross (i : ι) {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) R) :
      ‖f (b i) - f z‖ ≤ (K : ℝ) * ‖b i - z‖ := by
    rw [far hz, sub_zero, mark]
    refine (hv i i₀).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    have h₀ : R < ‖z‖ := lt_of_not_ge (fun e => hz (mem_closedBall_zero_iff.mpr e))
    have h₁ := norm_sub_le (b i) (b i - z)
    rw [sub_sub_cancel] at h₁
    linarith [bound i]
  have hl : LipschitzOnWith K f (range b ∪ (closedBall (0 : ℂ) R)ᶜ) := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr ?_
    rintro x (⟨i, rfl⟩ | hx) y (⟨j, rfl⟩ | hy)
    · rw [mark, mark, sub_sub_sub_cancel_right]
      exact hv i j
    · exact cross i hy
    · rw [norm_sub_rev, norm_sub_rev x]
      exact cross j hx
    · rw [far hx, far hy, sub_self, norm_zero]
      positivity
  obtain ⟨g, lg, eg⟩ := extendComplex hl
  refine ⟨g, lg, HasCompactSupport.intro (isCompact_closedBall 0 R) ?_, ?_⟩
  · exact fun z hz => (eg (.inr hz)).symm.trans (far hz)
  · exact fun i => (eg (.inl ⟨i, rfl⟩)).symm.trans (mark i)

private lemma dzbar_le {K : ℝ≥0} {g : ℂ → ℂ} (hl : LipschitzWith K g) (z : ℂ) :
    ‖dzbar g z‖ ≤ (K : ℝ) := by
  have hf : ‖fderiv ℝ g z‖ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitz ℝ hl
  have h₀ := (fderiv ℝ g z).le_opNorm (1 : ℂ)
  have h₁ := (fderiv ℝ g z).le_opNorm I
  rw [norm_one, mul_one] at h₀
  rw [norm_I, mul_one] at h₁
  unfold dzbar
  rw [norm_mul, norm_div, norm_one, norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_mul, norm_I, one_mul]
  linarith

/-- Cauchy–Pompeiu applied to each of the finitely many poles. -/
private lemma smoothPairing (b a : ι → ℂ) {g : ℂ → ℂ}
    (hd : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∑ i, a i * g (b i) = -(1 / (π : ℂ)) * ∫ z, kernel b a z * dzbar g z := by
  have hdc : HasCompactSupport (dzbar g) := by
    change HasCompactSupport ((fun A : ℂ →L[ℝ] ℂ => (1/2 : ℂ) * (A 1 + I * A I)) ∘
      (fun z => fderiv ℝ g z))
    exact (hc.fderiv (𝕜 := ℝ)).comp_left (by simp)
  have hcont : Continuous (dzbar g) := by
    have hf := hd.continuous_fderiv one_ne_zero
    unfold dzbar
    fun_prop
  obtain ⟨R, hR⟩ := hdc.isCompact.isBounded.subset_closedBall 0
  have hs (z : ℂ) (hz : R < ‖z‖) : dzbar g z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hz' => hz.not_ge (mem_closedBall_zero_iff.mp (hR hz'))
  have hmem : MemLp (dzbar g) 4 volume := hcont.memLp_of_hasCompactSupport hdc
  have hi (i : ι) : Integrable (fun z => a i * (dzbar g z / (z - b i))) :=
    (integrable_div_sub_of_memLp_of_support (p := 4) (by norm_num) (by norm_num)
      hmem hs (b i)).const_mul _
  have hp (i : ι) : a i * g (b i) =
      -(1 / (π : ℂ)) * ∫ z, a i * (dzbar g z / (z - b i)) := by
    rw [← cauchyTransform_dzbar hd hc (b i), cauchyTransform, integral_const_mul,
      mul_left_comm]
  have he (z : ℂ) : (∑ i, a i * (dzbar g z / (z - b i))) = kernel b a z * dzbar g z := by
    rw [kernel, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hp]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [he]

private lemma smoothPairing_le {K : ℝ≥0} {b a : ι → ℂ} {g : ℂ → ℂ}
    (hd : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hl : LipschitzWith K g)
    (h : Integrable (kernel b a)) :
    ‖∑ i, a i * g (b i)‖ ≤ (1 / 2) * (mass (kernel b a) * (K : ℝ)) := by
  rw [smoothPairing b a hd hc, norm_mul]
  have hp : ‖-(1 / (π : ℂ))‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_neg, norm_div, norm_one, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  refine mul_le_mul hp ?_ (norm_nonneg _) (by norm_num)
  rw [mass, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (h.norm.mul_const _) (.of_forall fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (dzbar_le hl z) (norm_nonneg _))

private lemma convolution_lip {K : ℝ≥0} {g : ℂ → ℂ} (hl : LipschitzWith K g)
    (φ : ContDiffBump (0 : ℂ)) :
    LipschitzWith K (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
  have he : ConvolutionExists (φ.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed
      hl.continuous.locallyIntegrable
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
  rw [convolution_def, convolution_def, ← integral_sub (he x).integrable (he y).integrable]
  calc
    _ ≤ ∫ z : ℂ, φ.normed volume z * ((K : ℝ) * ‖x - y‖) := by
      refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) ?_
      filter_upwards with z
      rw [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.lsmul_apply, ← smul_sub,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed z)]
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed z)
      simpa only [sub_sub_sub_cancel_right] using
        lipschitzWith_iff_norm_sub_le.mp hl (x - z) (y - z)
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

private lemma lipschitzPairing_le {K : ℝ≥0} {b a : ι → ℂ} {g : ℂ → ℂ}
    (hc : HasCompactSupport g) (hl : LipschitzWith K g)
    (h : Integrable (kernel b a)) :
    ‖∑ i, a i * g (b i)‖ ≤ (1 / 2) * (mass (kernel b a) * (K : ℝ)) := by
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  let G : ℕ → ℂ → ℂ :=
    fun n => (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht (z : ℂ) : Tendsto (fun n => G n z) atTop (𝓝 (g z)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hl.continuous z
  have hs : Tendsto (fun n => ∑ i, a i * G n (b i)) atTop (𝓝 (∑ i, a i * g (b i))) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (ht (b i))
  refine le_of_tendsto hs.norm (.of_forall fun n => ?_)
  have hφc : HasCompactSupport ((φ n).normed volume) := (φ n).hasCompactSupport_normed
  have hd : ContDiff ℝ 1 (G n) :=
    hφc.contDiff_convolution_left (n := 1) (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed hl.continuous.locallyIntegrable
  have hg : HasCompactSupport (G n) := hφc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hc
  exact smoothPairing_le hd hg (convolution_lip hl (φ n)) h

/-- A finite D-Lipschitz velocity assignment pairs with a sum of simple poles
at cost at most D times its area mass. Only the zeroth moment is needed here. -/
theorem pairing_le {b a V : ι → ℂ} {D : ℝ} (hb : Injective b)
    (ha : (∑ i, a i) = 0) (hD : 0 ≤ D)
    (hv : ∀ i j, ‖V i - V j‖ ≤ D * ‖b i - b j‖)
    (h : Integrable (kernel b a)) :
    ‖∑ i, a i * V i‖ ≤ D * mass (kernel b a) := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    exact mul_nonneg hD (integral_nonneg fun _ => norm_nonneg _)
  | inr hι =>
    let i₀ := Classical.choice hι
    let K : ℝ≥0 := ⟨D, hD⟩
    obtain ⟨g, hl, hc, he⟩ := compactVelocity (K := K) hb hv i₀
    have hp : ∑ i, a i * g (b i) = ∑ i, a i * V i := by
      simp_rw [he, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ha, zero_mul, sub_zero]
    rw [← hp]
    refine (lipschitzPairing_le hc hl h).trans ?_
    rw [NNReal.coe_add]
    change 1 / 2 * (mass (kernel b a) * (D + D)) ≤ D * mass (kernel b a)
    exact le_of_eq (by ring)

/-- Apply the estimate after any number of pushes, allowing arbitrary values
of the displayed differential at its finitely many marked points. -/
theorem Witness.norm_le_mass_of_lip {c L : ℂ} {N : ℕ} {Q : ℂ → ℂ} {D : ℝ}
    (hw : Witness c N L Q) (hb : Injective (fun i : Fin N => x c i.val))
    (hD : 0 ≤ D)
    (hv : ∀ i j : Fin N, ‖v c i.val - v c j.val‖ ≤ D * ‖x c i.val - x c j.val‖)
    (h : Integrable Q) : ‖L‖ ≤ D * mass Q := by
  obtain ⟨a, ha, _, hL, he⟩ := hw
  let b : Fin N → ℂ := fun i => x c i.val
  have heq : Q =ᵐ[volume] kernel b a := by
    filter_upwards [(finite_range b).countable.ae_notMem volume] with z hz
    exact he z hz
  have hm : mass Q = mass (kernel b a) := by
    unfold mass
    refine integral_congr_ae ?_
    filter_upwards [heq] with z hz
    exact congrArg norm hz
  rw [← hL, hm]
  exact pairing_le (V := fun i : Fin N => v c i.val) hb ha hD hv (h.congr heq)

end MandelbrotArea.Kurik.Rate
