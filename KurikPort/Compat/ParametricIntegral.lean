-- Adapted for Lean 4.35.0 in the Mandelbrot area project.
/-
Copyright (c) 2021 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot
-/
/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiation of parametric integrals on compact sets

Adapted from Mathlib 4.36.0, Analysis/Calculus/ParametricIntegral.lean and
Analysis/Calculus/ParametricIntervalIntegral.lean. The interval argument uses
the measurability of the interval directly. See LICENSE-Mathlib.
-/

public section

open TopologicalSpace MeasureTheory Filter Metric Set
open scoped Topology Filter Interval

section
variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A convenient special case of `hasFDerivAt_integral_of_dominated_of_fderiv_le`:
if there exist a neighbourhood `u` of `x₀` and a compact set `k` such that `F.uncurry : H × α → E`
is continuous and continuously differentiable in the first argument on `u ×ˢ k`, then for any
finite-measure set `s ⊆ k` a derivative of `fun x => ∫ a in s, F x a ∂μ` in `x₀` can be computed as
`∫ a in s, fderiv 𝕜 (fun x ↦ F x a) x₀ ∂μ`. -/
theorem hasFDerivAt_integral_of_continuousOn_fderiv [TopologicalSpace α]
    [OpensMeasurableSpace α] {F : H → α → E} {x₀ : H} {u : Set H} (hu : u ∈ 𝓝 x₀) {k s : Set α}
    (hk : IsCompact k) (hs : MeasurableSet s) (hs' : μ s ≠ ⊤) (hsk : s ⊆ k)
    (hF₁ : ContinuousOn F.uncurry (u ×ˢ k))
    (hF₂ : ∀ a ∈ k, DifferentiableOn 𝕜 (fun x ↦ F x a) u)
    (hF₃ : ContinuousOn (fun x ↦ fderiv 𝕜 (fun y ↦ F y x.2) x.1) (u ×ˢ k)) :
    HasFDerivAt (fun x => ∫ a in s, F x a ∂μ)
      (∫ a in s, fderiv 𝕜 (fun x ↦ F x a) x₀ ∂μ) x₀ := by
  have hxu := mem_of_mem_nhds hu
  let F' := fun x : H × α ↦ ‖fderiv 𝕜 (fun y ↦ F y x.2) x.1‖
  have hF' : ContinuousOn F' _ := continuous_norm.comp_continuousOn hF₃
  -- via a compactness argument, find an `ε > 0` such that `F'` is bounded on `ball x₀ ε × k`
  let ⟨v, hxv, hvu, hv, B, hB⟩ :
      ∃ v : Set H, x₀ ∈ v ∧ v ⊆ u ∧ IsOpen v ∧ ∃ B, ∀ x ∈ v ×ˢ k, F' x < B := by
    let ⟨B, hB⟩ := (isCompact_singleton.prod hk).bddAbove_image <|
      hF'.mono <| prod_mono_left <| singleton_subset_iff.2 hxu
    have ⟨v, hv, hv'⟩ := generalized_tube_lemma_left (s := {x₀}) isCompact_singleton
      hk (s' := u) (n := F' ⁻¹' (Iio (B + 1))) (by
        refine nhdsSetWithin_mono_left ?_ <| hF'.preimage_mem_nhdsSetWithin_of_mem_nhdsSet
          (t := Iic B) (u := Iio (B + 1)) <| isOpen_Iio.mem_nhdsSet.2 (by simp)
        intro x hx
        exact ⟨prod_mono_left (by simp [hxu]) hx, mem_upperBounds.1 hB _ <| mem_image_of_mem _ hx⟩)
    rw [nhdsSetWithin_singleton, nhdsWithin_eq_nhds.mpr hu] at hv
    obtain ⟨w, hwuv, hw, hxw⟩ := _root_.mem_nhds_iff.mp <| Filter.inter_mem hu hv
    exact ⟨w, hxw, hwuv.trans inter_subset_left, hw, B + 1,
      fun x hx ↦ hv' <| prod_mono_left (hwuv.trans inter_subset_right) hx⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ ↦ B)
    (F' := fun x a ↦ fderiv 𝕜 (fun x ↦ F x a) x) (hv.mem_nhds hxv)
  · refine eventually_of_mem hu fun x hx ↦ ?_
    apply (hF₁.uncurry_left _ hx).aestronglyMeasurable_of_subset_isCompact hk hs hsk
  · apply (hF₁.uncurry_left _ hxu).integrableOn_of_subset_isCompact hk hs hsk hs'
  · apply (hF₃.uncurry_left _ hxu).aestronglyMeasurable_of_subset_isCompact hk hs hsk
  · filter_upwards [ae_restrict_mem hs] with a ha x hx using (hB (x, a) ⟨hx, hsk ha⟩).le
  · apply integrableOn_const hs'
  · filter_upwards [ae_restrict_mem hs] with a ha x hx
    apply DifferentiableAt.hasFDerivAt
    exact (hF₂ a (hsk ha) x (hvu hx)).differentiableAt (mem_nhds_iff.mpr ⟨_, hvu, hv, hx⟩)

end

namespace intervalIntegral

variable {μ : Measure ℝ}

/-- A convenient special case of `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`:
if there exists a neighbourhood `u` of `x₀` such that `f.uncurry : H × ℝ → E` is continuous on
`u ×ˢ [[a, b]]` and differentiable on `u` in the first argument for every `t ∈ [[a, b]]` and that
derivative is continuous on `u ×ˢ [[a, b]]`, then a derivative of
`fun x => ∫ t in a..b, f x t ∂μ` in `x₀` can be computed as
`∫ t in a..b, fderiv 𝕜 (fun x ↦ f x t) x₀ ∂μ`. -/
theorem hasFDerivAt_integral_of_continuousOn_fderiv [IsLocallyFiniteMeasure μ]
    {f : H → ℝ → E} {x₀ : H} {u : Set H} (hu : u ∈ 𝓝 x₀) {a b : ℝ}
    (hF₁ : ContinuousOn f.uncurry (u ×ˢ [[a, b]]))
    (hF₂ : ∀ t ∈ [[a, b]], DifferentiableOn 𝕜 (fun x ↦ f x t) u)
    (hF₃ : ContinuousOn (fun x ↦ fderiv 𝕜 (fun y ↦ f y x.2) x.1) (u ×ˢ [[a, b]])) :
    HasFDerivAt (fun x => ∫ t in a..b, f x t ∂μ)
      (∫ t in a..b, fderiv 𝕜 (fun x ↦ f x t) x₀ ∂μ) x₀ := by
  wlog hab : a ≤ b with h
  · simp_rw [integral_symm b a]
    exact (h hu (uIcc_comm a b ▸ hF₁) (uIcc_comm a b ▸ hF₂) (uIcc_comm a b ▸ hF₃)
      (le_of_not_ge hab)).neg
  simp_rw [integral_of_le hab, ← uIoc_of_le hab]
  apply _root_.hasFDerivAt_integral_of_continuousOn_fderiv
    hu isCompact_uIcc measurableSet_uIoc ?_ uIoc_subset_uIcc hF₁ hF₂ hF₃
  exact ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne

end intervalIntegral

end

/-! The smooth interval version follows by induction since the partial derivative
is the composition of the full derivative with the first coordinate inclusion. -/

open scoped ContDiff

universe u v

section
variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
  {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : H × ℝ → E} {a b : ℝ}

private lemma contDiff_parametric_zero (hf : ContDiff ℝ 0 f) :
    ContDiff ℝ 0 (fun x ↦ ∫ t in a..b, f (x, t) ∂μ) := by
  refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => ?_)
  refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (F := fun y t => f (y, t)) (f := fun t => f (x, t)) ?_ ?_
  · exact Eventually.of_forall fun y =>
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine isCompact_uIcc.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y t => dist (f (x, t)) (f (y, t)) < ε) ?_
  intro t _
  have hc : Continuous (fun p : H × ℝ => dist (f (x, p.2)) (f p)) :=
    (hf.continuous.comp (continuous_const.prodMk continuous_snd)).dist hf.continuous
  exact hc.continuousAt.eventually_lt_const (by simpa using hε)

private lemma contDiff_parametric_succ {m : ℕ} (hf : ContDiff ℝ (↑m + 1) f)
    (ih : ∀ g : H × ℝ → H →L[ℝ] E, ContDiff ℝ m g →
      ContDiff ℝ m (fun x ↦ ∫ t in a..b, g (x, t) ∂μ)) :
    ContDiff ℝ (↑m + 1) (fun x ↦ ∫ t in a..b, f (x, t) ∂μ) := by
  let g := fun p : H × ℝ => fderiv ℝ (fun y ↦ f (y, p.2)) p.1
  have hd := (contDiff_succ_iff_fderiv.1 hf).1
  have hpartial (p : H × ℝ) :
      HasFDerivAt (fun y ↦ f (y, p.2))
        ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ H ℝ)) p.1 :=
    (hd p).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  have hg : ContDiff ℝ m g := by
    have he : g = fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ H ℝ) :=
      funext fun p => (hpartial p).fderiv
    rw [he]
    exact (contDiff_succ_iff_fderiv.1 hf).2.2.clm_comp contDiff_const
  have hdint (x : H) : HasFDerivAt (fun y => ∫ t in a..b, f (y, t) ∂μ)
      (∫ t in a..b, g (x, t) ∂μ) x :=
    intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (𝕜 := ℝ) (f := fun y t => f (y, t)) univ_mem hf.continuous.continuousOn
      (fun t _ y _ => (hpartial (y, t)).differentiableAt.differentiableWithinAt)
      hg.continuous.continuousOn
  refine contDiff_succ_iff_fderiv.2 ⟨fun x => (hdint x).differentiableAt, by simp, ?_⟩
  rw [funext (fun x => (hdint x).fderiv)]
  exact ih g hg

/-- Smooth dependence of the integral on the parameter over a fixed interval. -/
lemma ContDiff.parametric_intervalIntegral {n : ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ ∫ t in a..b, f (x, t) ∂μ) := by
  -- Taking a derivative changes the target universe from v to max u v.
  -- Keep both targets available throughout the induction.
  have h (m : ℕ) :
      (∀ {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y], ∀ g : H × ℝ → Y,
        ContDiff ℝ m g → ContDiff ℝ m (fun x ↦ ∫ t in a..b, g (x, t) ∂μ)) ∧
      (∀ {Y : Type (max u v)} [NormedAddCommGroup Y] [NormedSpace ℝ Y], ∀ g : H × ℝ → Y,
        ContDiff ℝ m g → ContDiff ℝ m (fun x ↦ ∫ t in a..b, g (x, t) ∂μ)) := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero]
      constructor <;> intro Y _ _ g hg <;> exact contDiff_parametric_zero hg
    | succ m ih =>
      simp only [Nat.cast_succ]
      constructor <;> intro Y _ _ g hg <;> exact contDiff_parametric_succ hg ih.2
  exact contDiff_iff_forall_nat_le.2 fun m hm =>
    (h m).1 f ((contDiff_iff_forall_nat_le.1 hf) m hm)

end

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {F : H → α → E} {s : Set H}

/-- Iterated differentiation under integral of `x ↦ ∫ F x a` on an open set `s`, assuming that each
function `x ↦ F x a` has a Taylor series of order `n`, with uniform integrability conditions on
the successive derivatives. -/
theorem hasFTaylorSeriesUpToOn_integral_of_le_bound {n : ℕ∞ω} {bound : ℕ → α → ℝ}
    {p : H → α → FormalMultilinearSeries 𝕜 H E} (hs : IsOpen s)
    (hF_meas : ∀ x ∈ s, ∀ (i : ℕ), i ≤ n → AEStronglyMeasurable (p x · i) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ∀ (i : ℕ), i ≤ n → ‖p x a i‖ ≤ bound i a)
    (bound_integrable : ∀ (i : ℕ), i ≤ n → Integrable (bound i) μ)
    (h_diff : ∀ᵐ a ∂μ, HasFTaylorSeriesUpToOn n (F · a) (p · a) s) :
    HasFTaylorSeriesUpToOn n (fun x ↦ ∫ a, F x a ∂μ) (fun x i ↦ ∫ a, p x a i ∂μ) s := by
  constructor
  · intro x hx
    simp only [ContinuousMultilinearMap.curry0_apply, Matrix.zero_empty]
    rw [ContinuousMultilinearMap.integral_apply]
    · apply integral_congr_ae
      filter_upwards [h_diff] with a ha
      simp [← ha.zero_eq x hx]
    · apply Integrable.mono' (bound_integrable 0 (by simp)) (hF_meas x hx 0 (by simp))
      filter_upwards [h_bound] with a ha using ha x hx 0 (by simp)
  · intro i hi x hx
    have h'i : (i + 1 : ℕ) ≤ n := ENat.add_one_natCast_le_withTop_of_lt hi
    apply HasFDerivAt.hasFDerivWithinAt
    change HasFDerivAt (fun x ↦ ∫ a, p x a i ∂μ)
      ((continuousMultilinearCurryLeftEquiv 𝕜 (fun i ↦ H) E).toContinuousLinearEquiv
        (∫ a, p x a i.succ ∂μ)) x
    have hcomm := ContinuousLinearEquiv.integral_comp_comm (μ := μ) (𝕜 := 𝕜)
      (E := H [×i + 1]→L[𝕜] E) (F := H →L[𝕜] H [×i]→L[𝕜] E)
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (i+1) ↦ H) E).toContinuousLinearEquiv
      (fun a ↦ p x a i.succ)
    erw [← hcomm]
    have s_mem : s ∈ 𝓝 x := hs.mem_nhds hx
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := s) (bound := bound (i + 1)) s_mem
    · filter_upwards [s_mem] with y hy using hF_meas _ hy _ hi.le
    · apply Integrable.mono' (bound_integrable i hi.le) (hF_meas _ hx _ hi.le)
      filter_upwards [h_bound] with a ha using ha x hx i hi.le
    · apply Continuous.comp_aestronglyMeasurable (by fun_prop)
      exact hF_meas x hx i.succ h'i
    · filter_upwards [h_bound] with a ha y hy
      simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
      exact ha _ hy _ h'i
    · apply bound_integrable _ h'i
    · filter_upwards [h_diff] with a ha y hy
      exact (ha.fderivWithin i hi y hy).hasFDerivAt (hs.mem_nhds hy)
  · intro i hi
    apply continuousOn_of_dominated (bound := bound i)
    · intro y hy
      exact hF_meas y hy i hi
    · intro y hy
      filter_upwards [h_bound] with a ha using ha y hy i hi
    · apply bound_integrable i hi
    · filter_upwards [h_diff] with a ha using ha.cont i hi

end
