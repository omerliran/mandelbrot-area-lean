module

public import KB.RateBranches

/-!
# The analytic obstruction to lossless branching

A pair of meromorphic coefficients cannot give equality in the triangle
inequality throughout an open patch if one has a pole and the other is
regular and nontrivial on the same connected region. Clearing denominators
allows the identity theorem to be applied directly across the poles.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Function Metric MLC.Quad
open scoped Topology Real Classical

namespace MandelbrotArea.Kurik.Rate

/-- If two analytic terms have zero loss on a patch, and only the second
vanishes at a point of the domain, it vanishes throughout that patch. -/
theorem eq_zero_of_triangleLoss_eq_zero {U B : Set ℂ} {F G : ℂ → ℂ} {a : ℂ}
    (hU : IsPreconnected U) (ha : a ∈ U) (hF : AnalyticOnNhd ℂ F U)
    (hG : AnalyticOnNhd ℂ G U) (hFa : F a ≠ 0) (hGa : G a = 0)
    (hB : IsOpen B) (hBU : B ⊆ U) (hzero : ∀ z ∈ B, triangleLoss (F z) (G z) = 0) :
    ∀ z ∈ B, G z = 0 := by
  intro z hz
  by_contra hgz
  let q := fun w => F w + G w
  have aq : AnalyticOnNhd ℂ q U := fun w hw => (hF w hw).add (hG w hw)
  have hq : q z ≠ 0 := by
    intro he
    have h := hzero z hz
    change ‖F z‖ + ‖G z‖ - ‖q z‖ = 0 at h
    rw [he, norm_zero, sub_zero] at h
    exact (add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hgz)).ne' h
  have hne := (aq z (hBU hz)).continuousAt.eventually_ne hq
  have hreal : ∀ᶠ w in 𝓝 z, (G w / q w).im = 0 := by
    filter_upwards [hB.mem_nhds hz, hne] with w hw hwq
    have h : ‖G w‖ + ‖q w - G w‖ - ‖q w‖ = 0 := by
      simpa only [q, add_sub_cancel_right, add_comm ‖G w‖, triangleLoss] using hzero w hw
    rw [(ratio_of_defect hwq h).1, Complex.ofReal_im]
  have hconst := eventually_const_of_real ((hG z (hBU hz)).div (aq z (hBU hz)) hq) hreal
  let k := G z / q z
  have ak : AnalyticOnNhd ℂ (fun w => k * q w) U := fun w hw => analyticAt_const.mul (aq w hw)
  have heq : EqOn G (fun w => k * q w) U := by
    refine hG.eqOn_of_preconnected_of_eventuallyEq ak hU (hBU hz) ?_
    filter_upwards [hconst, hne] with w hw hwq
    exact (div_eq_iff hwq).mp hw
  have hka : k * q a = 0 := (heq ha).symm.trans hGa
  have hqa : q a ≠ 0 := by simpa only [q, hGa, add_zero] using hFa
  exact (div_ne_zero hgz hq) ((mul_eq_zero.mp hka).resolve_right hqa)

/-- Clearing the two denominators only requires them to be nonzero on
the test patch. Other zeros between the patch and the pole are allowed. -/
theorem eq_zero_of_triangleLoss_div_eq_zero {U B : Set ℂ} {f g r s : ℂ → ℂ} {a : ℂ}
    (hU : IsPreconnected U) (ha : a ∈ U) (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U) (hr : AnalyticOnNhd ℂ r U) (hs : AnalyticOnNhd ℂ s U)
    (hfa : f a ≠ 0) (hra : r a = 0) (hsa : s a ≠ 0)
    (hB : IsOpen B) (hBU : B ⊆ U) (hrB : ∀ z ∈ B, r z ≠ 0) (hsB : ∀ z ∈ B, s z ≠ 0)
    (hzero : ∀ z ∈ B, triangleLoss (f z / r z) (g z / s z) = 0) :
    ∀ z ∈ B, g z = 0 := by
  have hF : AnalyticOnNhd ℂ (fun w => f w * s w) U := fun w hw => (hf w hw).mul (hs w hw)
  have hG : AnalyticOnNhd ℂ (fun w => g w * r w) U := fun w hw => (hg w hw).mul (hr w hw)
  have hloss (w : ℂ) (hw : w ∈ B) : triangleLoss (f w * s w) (g w * r w) = 0 := by
    have h := triangleLoss_mul (r w * s w) (f w / r w) (g w / s w)
    have hw₁ := hrB w hw
    have hw₂ := hsB w hw
    rw [show r w * s w * (f w / r w) = f w * s w by field_simp,
      show r w * s w * (g w / s w) = g w * r w by field_simp,
      hzero w hw, mul_zero] at h
    exact h
  intro z hz
  have h := eq_zero_of_triangleLoss_eq_zero hU ha hF hG (mul_ne_zero hfa hsa)
    (by simp [hra]) hB hBU hloss z hz
  exact (mul_eq_zero.mp h).resolve_right (hrB z hz)

/-- The two square-root branches have strictly positive loss somewhere
on every open test patch inside a connected comparison region containing
the simple zero. The reflected coefficient may have a critical point at
the reflected mark. No injectivity of the limiting chart is required. -/
theorem exists_pos_triangleLoss_reflected {Ω U B : Set ℂ} {Ψ : ℂ → ℂ} {a k l : ℂ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hΨ : DifferentiableOn ℂ Ψ Ω)
    (hU : IsPreconnected U) (hu : U ⊆ Ω) (hv : MapsTo (fun z => -z) U Ω)
    (ha : a ∈ U) (h₀ : Ψ a = 0) (h₁ : Ψ (-a) ≠ 0) (h₂ : deriv Ψ a ≠ 0)
    (hB : IsOpen B) (hne : B.Nonempty) (hBU : B ⊆ U)
    (hr : ∀ z ∈ B, Ψ z ≠ 0) (hs : ∀ z ∈ B, Ψ (-z) ≠ 0)
    (hk : k ≠ 0) (hl : l ≠ 0) :
    ∃ z ∈ B, 0 < triangleLoss (k * (deriv Ψ z ^ 2 / Ψ z))
      (l * (deriv Ψ (-z) ^ 2 / Ψ (-z))) := by
  by_contra! hzero
  have han := hΨ.analyticOnNhd hΩ
  have hf : AnalyticOnNhd ℂ (fun z => k * deriv Ψ z ^ 2) U := fun z hz =>
    analyticAt_const.mul ((han.deriv z (hu hz)).pow 2)
  have hg : AnalyticOnNhd ℂ (fun z => l * deriv Ψ (-z) ^ 2) U := fun z hz =>
    analyticAt_const.mul ((AnalyticAt.comp (g := deriv Ψ) (f := fun w => -w)
      (han.deriv (-z) (hv hz)) analyticAt_id.neg).pow 2)
  have hsn : AnalyticOnNhd ℂ (fun z => Ψ (-z)) U := fun z hz =>
    AnalyticAt.comp (g := Ψ) (f := fun w => -w) (han (-z) (hv hz)) analyticAt_id.neg
  have hgg : ∀ z ∈ B, l * deriv Ψ (-z) ^ 2 = 0 := by
    refine eq_zero_of_triangleLoss_div_eq_zero hU ha hf hg (han.mono hu) hsn
      (mul_ne_zero hk (pow_ne_zero 2 h₂)) h₀ h₁ hB hBU hr hs ?_
    intro z hz
    simp only [mul_div_assoc]
    exact le_antisymm (hzero z hz) (triangleLoss_nonneg _ _)
  obtain ⟨z, hz⟩ := hne
  refine h₂ (han.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc
    (hv (hBU hz)) ?_ (hu ha))
  have hn : ∀ᶠ w : ℂ in 𝓝 (-z), -w ∈ B :=
    continuous_neg.continuousAt.eventually (hB.eventually_mem (by simpa using hz : - -z ∈ B))
  filter_upwards [hn] with w hw
  have he := hgg (-w) hw
  change deriv Ψ w = 0
  simpa only [neg_neg, mul_eq_zero, hl, false_or, pow_eq_zero_iff (by decide : 2 ≠ 0)] using he

/-- A comparison disk exists on every domain containing the two marks.
The test patch can be any open subset of that disk avoiding both
denominators. The two signs from reflected differentiation square out. -/
theorem exists_pos_triangleLoss_reflected_near {Ω : Set ℂ} {Ψ : ℂ → ℂ} {a k : ℂ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hΨ : DifferentiableOn ℂ Ψ Ω)
    (ha : a ∈ Ω) (hma : -a ∈ Ω) (h₀ : Ψ a = 0) (h₁ : Ψ (-a) ≠ 0)
    (h₂ : deriv Ψ a ≠ 0) (hk : k ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ B : Set ℂ, IsOpen B → B.Nonempty → B ⊆ ball a r →
      (∀ z ∈ B, Ψ z ≠ 0) → (∀ z ∈ B, Ψ (-z) ≠ 0) →
      ∃ z ∈ B, 0 < triangleLoss (k * (deriv Ψ z ^ 2 / Ψ z))
        (k * (deriv Ψ (-z) ^ 2 / Ψ (-z))) := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hΩ.mem_nhds ha) ((hΩ.preimage continuous_neg).mem_nhds (x := a) hma))
  refine ⟨r, hr, fun B hB hn hs hrB hsB => ?_⟩
  exact exists_pos_triangleLoss_reflected hΩ hc hΨ (convex_ball a r).isPreconnected
    (fun _ hz => (hrΩ hz).1) (fun _ hz => (hrΩ hz).2) (mem_ball_self hr) h₀ h₁ h₂
    hB hn hs hrB hsB hk hk

/-- Losses need only converge pointwise. A vanishing integral bound and
integrability are required eventually, with no common dominating function. -/
theorem eq_zero_of_small_loss {ι : Type*} {p : Filter ι} [p.NeBot] [IsCountablyGenerated p]
    {B : Set ℂ} {L : ι → ℂ → ℝ} {F : ℂ → ℝ} {E : ι → ℝ}
    (hB : IsOpen B) (hF : ContinuousOn F B) (hn : ∀ z ∈ B, 0 ≤ F z)
    (hpt : ∀ z ∈ B, Tendsto (fun i => L i z) p (𝓝 (F z)))
    (hE : Tendsto E p (𝓝 0))
    (hL : ∀ᶠ i in p, IntegrableOn (L i) B ∧ (∀ z ∈ B, 0 ≤ L i z) ∧ (∫ z in B, L i z) ≤ E i) :
    ∀ z ∈ B, F z = 0 := by
  let G := fun (i : ι) (z : ℂ) =>
    if IntegrableOn (L i) B then ENNReal.ofReal (L i z) else 0
  have hm (i : ι) : AEMeasurable (G i) (volume.restrict B) := by
    by_cases hi : IntegrableOn (L i) B
    · simpa only [G, ite_eq_left hi] using hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    · simp only [G, ite_eq_right hi]
      exact aemeasurable_const
  have hp (z : ℂ) (hz : z ∈ B) :
      Tendsto (fun i => G i z) p (𝓝 (ENNReal.ofReal (F z))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp (hpt z hz)).congr' ?_
    filter_upwards [hL] with i hi
    exact (ite_eq_left hi.1).symm
  have ht : Tendsto (fun i => ∫⁻ z in B, G i z) p (𝓝 0) := by
    have hE' : Tendsto (fun i => ENNReal.ofReal (E i)) p (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hE
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE'
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hL] with i hi
    have hnn : 0 ≤ᵐ[volume.restrict B] L i := by
      filter_upwards [ae_restrict_mem hB.measurableSet] with z hz using hi.2.1 z hz
    change (∫⁻ z in B, G i z) ≤ _
    simp only [G, ite_eq_left hi.1]
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hnn]
    exact ENNReal.ofReal_le_ofReal hi.2.2
  have h0 : ∫⁻ z in B, ENNReal.ofReal (F z) = 0 := by
    apply le_antisymm _ zero_le
    rw [← ht.liminf_eq]
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le' (u := p) hm)
    exact setLIntegral_congr_fun hB.measurableSet fun z hz => (hp z hz).liminf_eq.symm
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (F z)) (volume.restrict B) :=
    (hF.aemeasurable hB.measurableSet).ennreal_ofReal
  have hae : F =ᵐ[volume.restrict B] fun _ => 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hmeas).mp h0, ae_restrict_mem hB.measurableSet]
      with z hz hzB
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (hn z hzB)
  exact fun _ hz => Measure.eqOn_open_of_ae_eq hae hB hF continuousOn_const hz

/-- The end of the slow zoom argument. The normalized loss may vary
arbitrarily with the scale, provided that it has the indicated pointwise
limit on the fixed open patch. -/
theorem false_of_small_loss_reflected {ι : Type*} {p : Filter ι} [p.NeBot]
    [IsCountablyGenerated p] {L : ι → ℂ → ℝ} {E : ι → ℝ}
    {Ω U B : Set ℂ} {Ψ : ℂ → ℂ} {a k l : ℂ}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hΨ : DifferentiableOn ℂ Ψ Ω)
    (hU : IsPreconnected U) (hu : U ⊆ Ω) (hv : MapsTo (fun z => -z) U Ω)
    (ha : a ∈ U) (h₀ : Ψ a = 0) (h₁ : Ψ (-a) ≠ 0) (h₂ : deriv Ψ a ≠ 0)
    (hB : IsOpen B) (hne : B.Nonempty) (hBU : B ⊆ U)
    (hr : ∀ z ∈ B, Ψ z ≠ 0) (hs : ∀ z ∈ B, Ψ (-z) ≠ 0)
    (hk : k ≠ 0) (hl : l ≠ 0)
    (hpt : ∀ z ∈ B, Tendsto (fun i => L i z) p
      (𝓝 (triangleLoss (k * (deriv Ψ z ^ 2 / Ψ z))
        (l * (deriv Ψ (-z) ^ 2 / Ψ (-z))))))
    (hE : Tendsto E p (𝓝 0))
    (hL : ∀ᶠ i in p, IntegrableOn (L i) B ∧ (∀ z ∈ B, 0 ≤ L i z) ∧ (∫ z in B, L i z) ≤ E i) :
    False := by
  have hA := hΨ.analyticOnNhd hΩ
  have hneg : MapsTo (fun z => -z) B Ω := fun _ hz => hv (hBU hz)
  have c₁ : ContinuousOn (fun z => k * (deriv Ψ z ^ 2 / Ψ z)) B :=
    continuousOn_const.mul (((hA.deriv.continuousOn.mono (hBU.trans hu)).pow 2).div
      (hA.continuousOn.mono (hBU.trans hu)) hr)
  have c₂ : ContinuousOn (fun z => l * (deriv Ψ (-z) ^ 2 / Ψ (-z))) B :=
    continuousOn_const.mul (((hA.deriv.continuousOn.comp continuous_neg.continuousOn hneg).pow 2).div
      (hA.continuousOn.comp continuous_neg.continuousOn hneg) hs)
  have hzero := eq_zero_of_small_loss hB ((c₁.norm.add c₂.norm).sub (c₁.add c₂).norm)
    (fun _ _ => triangleLoss_nonneg _ _) hpt hE hL
  obtain ⟨z, hz, hpos⟩ := exists_pos_triangleLoss_reflected hΩ hc hΨ hU hu hv ha h₀ h₁ h₂
    hB hne hBU hr hs hk hl
  exact hpos.ne' (hzero z hz)

end MandelbrotArea.Kurik.Rate
