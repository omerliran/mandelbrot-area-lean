module

public import MandelbrotArea.PrincipalNestWinding
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Holomorphic pullback of winding numbers and unconditional principal-nest recurrence

Advances goal:4f6cde68 (Avila-Moreira Theorem B.1) beyond PrincipalNestWinding.lean:

1. **Integral formula and product rule for loopWind**:
   - integral_deriv_div_sub_eq_loopWind: for a C¹ closed curve γ on [0, 1] avoiding w,
     ∫ t in 0..1, deriv γ t / (γ t - w) = (loopWind γ w : ℂ) * (2 * π * I).
   - loopWind_mul_zero: loopWind (fun t ↦ α t * β t) 0 = loopWind α 0 + loopWind β 0.

2. **Dixon's homological Cauchy theorem**:
   - integral_holomorphic_comp_curve_eq_zero: if U ⊆ ℂ is open, f is holomorphic on U,
     γ is a C¹ closed curve in U, and loopWind γ z = 0 for all z ∈ Uᶜ, then
     ∫ t in 0..1, f (γ t) * deriv γ t = 0.

3. **Univalent holomorphic pullback preserves winding numbers**:
   - loopWind_comp_of_holomorphic_injOn: if U ⊆ ℂ is open, bounded, with IsConnected Uᶜ,
     h is holomorphic and injective on U with deriv h w₀ ≠ 0 at w₀ ∈ U, and γ is a C¹
     closed curve in U \ {w₀}, then loopWind (h ∘ γ) (h w₀) = loopWind γ w₀.

4. **Discharging the pullback odd-winding hypothesis in the principal nest**:
   - loopWind_invFunOn_iter_quad_eq: for any C¹ closed curve γ'' in Y_k \ closure Y_{k+1},
     the canonical pullback by (quad c)^[r_{k+1} - 1] on quad c '' I_open has winding number
     around c equal to loopWind γ'' 0.
   - two_mul_outer_add_prev_annulus_le_two_mul_succ_oddWinding: unconditional two-term
     principal-nest modulus recurrence on oddWindingCurves (no pullback odd-winding assumption).
   - two_mul_outer_add_prev_annulus_le_two_mul_succ_oddWinding_closed: self-closing recurrence
     with oddWindingCurves (Y_{k+1} \ closure Y_{k+2}) 0 on the right-hand side.
   - volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_oddWinding_modulus:
     connects lower bounds on oddWindingCurves (Y_k \ closure Y_{k+1}) 0 directly to
     volume (⋂ k, yoccozPrincipalPiece c angles R d₀ k) = 0.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open Renorm Renorm.Julia

/-! ### 1. Integral formula and product rule for loopWind -/

/-- For a C¹ closed curve γ on [0, 1] avoiding w, the logarithmic integral equals
(loopWind γ w : ℂ) * (2 * π * I). -/
public theorem integral_deriv_div_sub_eq_loopWind {γ : ℝ → ℂ} {w : ℂ}
    (hclosed : γ 0 = γ 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t)
    (hcont_d : ContinuousOn (deriv γ) (Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, deriv γ t / (γ t - w)) =
      (loopWind γ w : ℂ) * (2 * ↑Real.pi * Complex.I) := by
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn (fun t ↦ deriv γ t / (γ t - w)) (Icc (0 : ℝ) 1) :=
    hcont_d.div (hγ_cont.sub continuousOn_const) (fun t ht ↦ sub_ne_zero.mpr (hne t ht))
  let L : ℝ → ℂ := fun t ↦ Complex.log (γ 0 - w) + ∫ s in (0 : ℝ)..t, deriv γ s / (γ s - w)
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) := by
    refine continuousOn_const.add ?_
    have hint01 : IntervalIntegrable (fun s ↦ deriv γ s / (γ s - w)) volume 0 1 := by
      refine hf_cont.intervalIntegrable_of_Icc zero_le_one
    rw [← uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' hint01 left_mem_uIcc
  have hL_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt L (deriv γ t / (γ t - w)) t := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hint : IntervalIntegrable (fun s ↦ deriv γ s / (γ s - w)) volume 0 t :=
      (hf_cont.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht_icc)).intervalIntegrable
    have hcont_at : ContinuousAt (fun s ↦ deriv γ s / (γ s - w)) t :=
      hf_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsm : StronglyMeasurableAtFilter (fun s ↦ deriv γ s / (γ s - w)) (𝓝 t) volume :=
      (hf_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have h1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, deriv γ s / (γ s - w))
        (deriv γ t / (γ t - w)) t :=
      intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
    simpa [L] using h1.const_add (Complex.log (γ 0 - w))
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-L t) * (γ t - w)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (Complex.continuous_exp.comp_continuousOn hL_cont.neg).mul (hγ_cont.sub continuousOn_const)
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have h1 : HasDerivAt (fun s ↦ -L s) (-(deriv γ t / (γ t - w))) t := (hL_deriv t ht).neg
    have h2 : HasDerivAt (fun s ↦ Complex.exp (-L s))
        (Complex.exp (-L t) * -(deriv γ t / (γ t - w))) t :=
      (Complex.hasDerivAt_exp (-L t)).comp t h1
    have h3 : HasDerivAt (fun s ↦ γ s - w) (deriv γ t) t := (hdiff t ht_icc).sub_const w
    have hzero : Complex.exp (-L t) * -(deriv γ t / (γ t - w)) * (γ t - w) +
        Complex.exp (-L t) * deriv γ t = 0 := by
      have hne_t : γ t - w ≠ 0 := sub_ne_zero.mpr (hne t ht_icc)
      field_simp [hne_t]
      ring
    convert h2.mul h3 using 1
    exact hzero.symm
  have hg_eq : ∀ t ∈ Icc (0 : ℝ) 1, g t = g 0 := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hg_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hg_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩)
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hg0 : g 0 = 1 := by
    simp only [g, L, intervalIntegral.integral_same, add_zero, Complex.exp_neg]
    have hne0 : γ 0 - w ≠ 0 := sub_ne_zero.mpr (hne 0 ⟨le_rfl, zero_le_one⟩)
    rw [Complex.exp_log hne0, inv_mul_cancel₀ hne0]
  have hL_exp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = γ t - w := by
    intro t ht
    have hgt : Complex.exp (-L t) * (γ t - w) = 1 := (hg_eq t ht).trans hg0
    calc Complex.exp (L t)
        = Complex.exp (L t) * (Complex.exp (-L t) * (γ t - w)) := by rw [hgt, mul_one]
      _ = (Complex.exp (L t) * Complex.exp (-L t)) * (γ t - w) := by ring
      _ = γ t - w := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hspec := loopWind_spec hγ_cont hclosed hne hL_cont hL_exp
  have hsub : L 1 - L 0 = ∫ t in (0 : ℝ)..1, deriv γ t / (γ t - w) := by
    simp [L]
  exact hsub.symm.trans hspec

/-- Winding number around 0 is additive under pointwise multiplication of non-vanishing loops. -/
public theorem loopWind_mul_zero {α β : ℝ → ℂ}
    (hα_cont : ContinuousOn α (Icc (0 : ℝ) 1)) (hα_cl : α 0 = α 1)
    (hα_ne : ∀ t ∈ Icc (0 : ℝ) 1, α t ≠ 0)
    (hβ_cont : ContinuousOn β (Icc (0 : ℝ) 1)) (hβ_cl : β 0 = β 1)
    (hβ_ne : ∀ t ∈ Icc (0 : ℝ) 1, β t ≠ 0) :
    loopWind (fun t ↦ α t * β t) 0 = loopWind α 0 + loopWind β 0 := by
  obtain ⟨Lα, hLα_cont, hLα_exp⟩ := exists_continuousOn_exp_lift hα_cont hα_ne
  obtain ⟨Lβ, hLβ_cont, hLβ_exp⟩ := exists_continuousOn_exp_lift hβ_cont hβ_ne
  have hspecα := loopWind_spec hα_cont hα_cl hα_ne hLα_cont (fun t ht ↦ by simpa using hLα_exp t ht)
  have hspecβ := loopWind_spec hβ_cont hβ_cl hβ_ne hLβ_cont (fun t ht ↦ by simpa using hLβ_exp t ht)
  refine loopWind_eq_of_lift (hα_cont.mul hβ_cont) (by simp [hα_cl, hβ_cl])
    (fun t ht ↦ mul_ne_zero (hα_ne t ht) (hβ_ne t ht))
    (hLα_cont.add hLβ_cont)
    (fun t ht ↦ by simp [Complex.exp_add, hLα_exp t ht, hLβ_exp t ht]) ?_
  simp only [Pi.add_apply]
  push_cast
  linear_combination hspecα + hspecβ

/-! ### 2. Dixon's homological Cauchy theorem -/

private lemma dslope_comm (f : ℂ → ℂ) (z w : ℂ) : dslope f z w = dslope f w z := by
  by_cases h : w = z
  · subst h; rfl
  · rw [dslope_of_ne f h, dslope_of_ne f (Ne.symm h), slope_def_field, slope_def_field]
    have h1 : w - z ≠ 0 := sub_ne_zero.mpr h
    have h2 : z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [h1, h2]
    ring

open Classical in
private lemma dixon_entire_eq_zero {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hmaps : γ '' Icc (0 : ℝ) 1 ⊆ U)
    (hclosed : γ 0 = γ 1)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t)
    (hcont_d : ContinuousOn (deriv γ) (Icc (0 : ℝ) 1))
    (hwind0 : ∀ z ∈ Uᶜ, loopWind γ z = 0) :
    let h₁ : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, dslope f z (γ t) * deriv γ t
    let h₂ : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, (f (γ t) / (γ t - z)) * deriv γ t
    ∀ z : ℂ, (if z ∈ U then h₁ z else h₂ z) = 0 := by
  intro h₁ h₂
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt
  have hK_comp : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hγ_cont
  let W : Set ℂ := {z : ℂ | z ∉ γ '' Icc (0 : ℝ) 1 ∧ loopWind γ z = 0}
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]
    intro z hz
    have hpos : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, δ < ‖γ t - z‖ := by
      have hne_z : ∀ w ∈ γ '' Icc (0 : ℝ) 1, 0 < dist w z := fun w hw ↦
        dist_pos.mpr (fun heq ↦ hz.1 (heq ▸ hw))
      obtain ⟨w₀, hw₀, hmin⟩ := hK_comp.exists_isMinOn
        ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
        (continuous_id.dist continuous_const).continuousOn
      have hd_pos : 0 < ‖w₀ - z‖ := by simpa [dist_eq_norm] using hne_z w₀ hw₀
      refine ⟨‖w₀ - z‖ / 2, half_pos hd_pos, fun t ht ↦ ?_⟩
      have hle : ‖w₀ - z‖ ≤ ‖γ t - z‖ := by simpa [dist_eq_norm] using hmin ⟨t, ht, rfl⟩
      linarith
    obtain ⟨δ, hδ, hdist⟩ := hpos
    refine ⟨δ, hδ, fun z' hz' ↦ ?_⟩
    have hlt : ∀ t ∈ Icc (0 : ℝ) 1, ‖z' - z‖ < ‖γ t - z‖ := fun t ht ↦ by
      have h1 : ‖z' - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz'
      exact lt_trans h1 (hdist t ht)
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := hmem
      exact lt_irrefl _ (hlt t ht)
    · rw [loopWind_eq_of_dist_lt hγ_cont hclosed (fun t ht heq ↦ hz.1 ⟨t, ht, heq⟩) hlt]
      exact hz.2
  have hagree : ∀ z ∈ U ∩ W, h₁ z = h₂ z := by
    intro z ⟨hzU, hzW⟩
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z := fun t ht heq ↦ hzW.1 ⟨t, ht, heq⟩
    have h1_int : IntervalIntegrable (fun t ↦ (f (γ t) / (γ t - z)) * deriv γ t) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (((hf.continuousOn.comp hγ_cont (fun t ht ↦ hmaps ⟨t, ht, rfl⟩)).div
        (hγ_cont.sub continuousOn_const) (fun t ht ↦ sub_ne_zero.mpr (hne t ht))).mul hcont_d)
    have h2_int : IntervalIntegrable (fun t ↦ f z * (deriv γ t / (γ t - z))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (hcont_d.div (hγ_cont.sub continuousOn_const)
        (fun t ht ↦ sub_ne_zero.mpr (hne t ht)))
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        dslope f z (γ t) * deriv γ t =
          (f (γ t) / (γ t - z)) * deriv γ t - f z * (deriv γ t / (γ t - z)) := by
      intro t ht
      rw [dslope_of_ne f (hne t ht), slope_def_field]
      have hne_t : γ t - z ≠ 0 := sub_ne_zero.mpr (hne t ht)
      field_simp [hne_t]
    have heq_int : h₁ z = ∫ t in (0 : ℝ)..1,
        ((f (γ t) / (γ t - z)) * deriv γ t - f z * (deriv γ t / (γ t - z))) :=
      intervalIntegral.integral_congr (fun t ht ↦ hpt t (by simpa [uIcc_of_le zero_le_one] using ht))
    rw [heq_int, intervalIntegral.integral_sub h1_int h2_int,
      intervalIntegral.integral_const_mul,
      integral_deriv_div_sub_eq_loopWind hclosed hne hdiff hcont_d, hzW.2]
    simp [h₂]
  let H : ℂ → ℂ := fun z ↦ if z ∈ U then h₁ z else h₂ z
  have hH_eq_h₁ : ∀ z ∈ U, H z = h₁ z := fun z hz ↦ ite_eq_left_iff.mpr fun hnu ↦ absurd hz hnu
  have hH_eq_h₂ : ∀ z ∈ W, H z = h₂ z := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · rw [hH_eq_h₁ z hzU, hagree z ⟨hzU, hz⟩]
    · exact ite_eq_right_iff.mpr fun hu ↦ absurd hu hzU
  -- Bounds on |f(γ t)| and |deriv γ t| on [0, 1]
  have hfγ_cont : ContinuousOn (fun t ↦ f (γ t)) (Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp hγ_cont (fun t ht ↦ hmaps ⟨t, ht, rfl⟩)
  obtain ⟨M_fγ, hM_fγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hfγ_cont
  obtain ⟨M_dγ, hM_dγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
  have hM_fγ_nn : 0 ≤ M_fγ := le_trans (norm_nonneg _) (hM_fγ 0 ⟨le_rfl, zero_le_one⟩)
  have hM_dγ_nn : 0 ≤ M_dγ := le_trans (norm_nonneg _) (hM_dγ 0 ⟨le_rfl, zero_le_one⟩)
  -- Holomorphicity of h₂ on W
  have hh₂_diff : DifferentiableOn ℂ h₂ W := by
    intro z₀ hz₀
    have hpos : ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, 2 * r ≤ ‖γ t - z₀‖ := by
      obtain ⟨w₀, hw₀, hmin⟩ := hK_comp.exists_isMinOn
        ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
        (continuous_id.dist continuous_const).continuousOn
      have hne_w0 : w₀ ≠ z₀ := fun heq ↦ hz₀.1 (heq ▸ hw₀)
      have hd_pos : 0 < ‖w₀ - z₀‖ := by simpa [dist_eq_norm] using dist_pos.mpr hne_w0
      refine ⟨‖w₀ - z₀‖ / 2, half_pos hd_pos, fun t ht ↦ ?_⟩
      have hle : ‖w₀ - z₀‖ ≤ ‖γ t - z₀‖ := by simpa [dist_eq_norm] using hmin ⟨t, ht, rfl⟩
      linarith
    obtain ⟨r, hr, hdist⟩ := hpos
    have hdist_ball : ∀ z ∈ ball z₀ r, ∀ t ∈ Icc (0 : ℝ) 1, r ≤ ‖γ t - z‖ := by
      intro z hz t ht
      have h1 : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 := hdist t ht
      have htri : ‖γ t - z₀‖ ≤ ‖γ t - z‖ + ‖z - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (γ t - z) (z - z₀)
      linarith
    let F : ℂ → ℝ → ℂ := fun z t ↦ (f (γ t) / (γ t - z)) * deriv γ t
    let F' : ℂ → ℝ → ℂ := fun z t ↦ (f (γ t) / (γ t - z) ^ 2) * deriv γ t
    have hF_meas : ∀ z ∈ ball z₀ r,
        AEStronglyMeasurable (F z) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      intro z hz
      have hcont : ContinuousOn (F z) (Icc (0 : ℝ) 1) :=
        (hfγ_cont.div (hγ_cont.sub continuousOn_const) (fun t ht ↦
          norm_pos_iff.mp (lt_of_lt_of_le hr (hdist_ball z hz t ht)))).mul hcont_d
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : Integrable (F z₀) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hcont : ContinuousOn (F z₀) (Icc (0 : ℝ) 1) :=
        (hfγ_cont.div (hγ_cont.sub continuousOn_const) (fun t ht ↦
          norm_pos_iff.mp (lt_of_lt_of_le hr (hdist_ball z₀ (mem_ball_self hr) t ht)))).mul hcont_d
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hcont : ContinuousOn (F' z₀) (Icc (0 : ℝ) 1) :=
        (hfγ_cont.div ((hγ_cont.sub continuousOn_const).pow 2) (fun t ht ↦
          pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le hr
            (hdist_ball z₀ (mem_ball_self hr) t ht))))).mul hcont_d
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF'_bound : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ∀ z ∈ ball z₀ r, ‖F' z t‖ ≤ (M_fγ / r ^ 2) * M_dγ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hge : r ≤ ‖γ t - z‖ := hdist_ball z hz t ht'
      have hsq : r ^ 2 ≤ ‖γ t - z‖ ^ 2 := by nlinarith
      simp only [F', norm_mul, norm_div, norm_pow]
      refine mul_le_mul ?_ (hM_dγ t ht') (norm_nonneg _) (by positivity)
      exact div_le_div₀ hM_fγ_nn (hM_fγ t ht') (sq_pos_of_pos hr) hsq
    have hF_deriv : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ∀ z ∈ ball z₀ r, HasDerivAt (fun u ↦ F u t) (F' z t) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hne_tz : γ t - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr (hdist_ball z hz t ht'))
      have h1 : HasDerivAt (fun u : ℂ ↦ γ t - u) (-1) z := (hasDerivAt_id' z).const_sub (γ t)
      have h2 : HasDerivAt (fun u : ℂ ↦ (γ t - u)⁻¹) (-(-1) / (γ t - z) ^ 2) z :=
        h1.inv hne_tz
      have h3 : HasDerivAt (fun u : ℂ ↦ f (γ t) / (γ t - u)) (f (γ t) / (γ t - z) ^ 2) z := by
        simpa [div_eq_mul_inv] using h2.const_mul (f (γ t))
      exact h3.mul_const (deriv γ t)
    have hdiff_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hr)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr) hF_meas)
      hF_int hF'_meas hF'_bound (integrable_const _) hF_deriv).2
    have hEq : (fun z ↦ ∫ t in Ioc (0 : ℝ) 1, F z t) = h₂ := by
      ext z; simp [h₂, F, intervalIntegral.integral_of_le zero_le_one]
    rw [hEq] at hdiff_int
    exact hdiff_int.differentiableAt.differentiableWithinAt
  -- Holomorphicity of h₁ on U
  have hh₁_diff : DifferentiableOn ℂ h₁ U := by
    intro z₀ hz₀
    obtain ⟨r3, hr3_pos, hball3⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    set r : ℝ := r3 / 4
    have hr : 0 < r := by positivity
    have hcl3 : closedBall z₀ (3 * r) ⊆ U := by
      intro u hu
      apply hball3
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hu
      dsimp only [r] at hu
      linarith
    obtain ⟨M_ball, hM_ball⟩ := (isCompact_closedBall z₀ (3 * r)).exists_bound_of_continuousOn
      (hf.continuousOn.mono hcl3)
    have hM_ball_nn : 0 ≤ M_ball :=
      le_trans (norm_nonneg _) (hM_ball z₀ (mem_closedBall_self (by positivity)))
    have hf'_cont : ContinuousOn (deriv f) U :=
      (hf.deriv hU).continuousOn
    obtain ⟨M_f', hM_f'⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn
      (hf'_cont.mono (fun u hu ↦ hcl3 (closedBall_subset_closedBall (by linarith) hu)))
    have hM_f'_nn : 0 ≤ M_f' :=
      le_trans (norm_nonneg _) (hM_f' z₀ (mem_closedBall_self hr.le))
    let F : ℂ → ℝ → ℂ := fun z t ↦ dslope f z (γ t) * deriv γ t
    let F' : ℂ → ℝ → ℂ := fun z t ↦ deriv (fun u ↦ dslope f u (γ t)) z * deriv γ t
    have hF_meas : ∀ z ∈ ball z₀ r,
        AEStronglyMeasurable (F z) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      intro z hz
      have hzU : z ∈ U := hcl3 (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
      have hd_cont : ContinuousOn (dslope f z) U :=
        ((Complex.differentiableOn_dslope (hU.mem_nhds hzU)).mpr hf).continuousOn
      have hcont : ContinuousOn (F z) (Icc (0 : ℝ) 1) :=
        (hd_cont.comp hγ_cont (fun t ht ↦ hmaps ⟨t, ht, rfl⟩)).mul hcont_d
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : Integrable (F z₀) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hd_cont : ContinuousOn (dslope f z₀) U :=
        ((Complex.differentiableOn_dslope (hU.mem_nhds hz₀)).mpr hf).continuousOn
      have hcont : ContinuousOn (F z₀) (Icc (0 : ℝ) 1) :=
        (hd_cont.comp hγ_cont (fun t ht ↦ hmaps ⟨t, ht, rfl⟩)).mul hcont_d
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hderiv_ne : ∀ z ∈ U, ∀ w ∈ U, w ≠ z →
        deriv (fun u ↦ dslope f u w) z =
          (f w - f z) / (w - z) ^ 2 - deriv f z / (w - z) := by
      intro z hz w hw hne
      have hne' : w - z ≠ 0 := sub_ne_zero.mpr hne
      have hloc : (fun u ↦ dslope f u w) =ᶠ[𝓝 z] (fun u ↦ (f w - f u) / (w - u)) := by
        filter_upwards [isOpen_ne.mem_nhds (Ne.symm hne)] with u hu
        rw [dslope_of_ne f (Ne.symm hu), slope_def_field]
      have h1 : HasDerivAt (fun u ↦ f w - f u) (-deriv f z) z :=
        ((hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt).const_sub (f w)
      have h2 : HasDerivAt (fun u ↦ w - u) (-1) z := (hasDerivAt_id' z).const_sub w
      have h3 := h1.div h2 hne'
      have hval : ((-deriv f z) * (w - z) - (f w - f z) * (-1)) / (w - z) ^ 2 =
          (f w - f z) / (w - z) ^ 2 - deriv f z / (w - z) := by
        field_simp [hne']; ring
      rw [hval] at h3
      exact (h3.congr_of_eventuallyEq hloc).deriv
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      let S : Set ℝ := {t ∈ Ioc (0 : ℝ) 1 | γ t = z₀}
      have hS_meas : MeasurableSet S := by
        have hcl : IsClosed ({t ∈ Icc (0 : ℝ) 1 | γ t = z₀}) :=
          (hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        have hSeq : S = ({t ∈ Icc (0 : ℝ) 1 | γ t = z₀}) ∩ Ioc (0 : ℝ) 1 := by
          ext t
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Ioc_subset_Icc_self h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
        rw [hSeq]
        exact hcl.measurableSet.inter measurableSet_Ioc
      let g_off : ℝ → ℂ := fun t ↦
        ((f (γ t) - f z₀) / (γ t - z₀) ^ 2 - deriv f z₀ / (γ t - z₀)) * deriv γ t
      let g_on : ℝ → ℂ := fun t ↦ deriv (fun u ↦ dslope f u z₀) z₀ * deriv γ t
      have hg_off_meas : AEStronglyMeasurable g_off ((volume.restrict (Ioc (0 : ℝ) 1)).restrict Sᶜ) := by
        rw [Measure.restrict_restrict hS_meas.compl]
        have hcont_off : ContinuousOn g_off (Sᶜ ∩ Ioc (0 : ℝ) 1) := by
          have hsub : Sᶜ ∩ Ioc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := fun t ht ↦ Ioc_subset_Icc_self ht.2
          have hne_off : ∀ t ∈ Sᶜ ∩ Ioc (0 : ℝ) 1, γ t - z₀ ≠ 0 := fun t ht h0 ↦
            ht.1 ⟨ht.2, sub_eq_zero.mp h0⟩
          have h1 : ContinuousOn (fun t ↦ f (γ t) - f z₀) (Sᶜ ∩ Ioc (0 : ℝ) 1) :=
            (hfγ_cont.sub continuousOn_const).mono hsub
          have h2 : ContinuousOn (fun t ↦ γ t - z₀) (Sᶜ ∩ Ioc (0 : ℝ) 1) :=
            (hγ_cont.sub continuousOn_const).mono hsub
          have h3 : ContinuousOn (deriv γ) (Sᶜ ∩ Ioc (0 : ℝ) 1) := hcont_d.mono hsub
          exact ((h1.div (h2.pow 2) (fun t ht ↦ pow_ne_zero 2 (hne_off t ht))).sub
            (continuousOn_const.div h2 hne_off)).mul h3
        exact hcont_off.aestronglyMeasurable (hS_meas.compl.inter measurableSet_Ioc)
      have hg_on_meas : AEStronglyMeasurable g_on ((volume.restrict (Ioc (0 : ℝ) 1)).restrict S) :=
        (aestronglyMeasurable_const.mul
          ((hcont_d.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).restrict
      have hpiece : AEStronglyMeasurable (S.piecewise g_on g_off) (volume.restrict (Ioc (0 : ℝ) 1)) :=
        AEStronglyMeasurable.piecewise hS_meas.nullMeasurableSet hg_on_meas hg_off_meas
      refine hpiece.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases htz : γ t = z₀
      · have htS : t ∈ S := ⟨ht, htz⟩
        simp [Set.piecewise, htS, g_on, F', htz]
      · have htS : t ∉ S := fun h ↦ htz h.2
        simp only [Set.piecewise, htS, ↓reduceIte, g_off, F']
        rw [hderiv_ne z₀ hz₀ (γ t) (hmaps ⟨t, Ioc_subset_Icc_self ht, rfl⟩) htz]
    let C_bound : ℝ := max (2 * (max M_fγ M_ball) / r ^ 2 + M_f' / r) (4 * M_ball / r ^ 2) * M_dγ
    have hF'_bound : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ∀ z ∈ ball z₀ r, ‖F' z t‖ ≤ C_bound := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hzU : z ∈ U := hcl3 (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
      have hwU : γ t ∈ U := hmaps ⟨t, ht', rfl⟩
      simp only [F', norm_mul]
      refine mul_le_mul ?_ (hM_dγ t ht') (norm_nonneg _) (by positivity)
      by_cases hw_ball : γ t ∈ ball z₀ (2 * r)
      · -- Case B: γ t ∈ ball z₀ (2 * r). Use maximum modulus principle twice.
        refine le_trans ?_ (le_max_right _ _)
        let gw : ℂ → ℂ := dslope f (γ t)
        have hgw_eq : (fun u ↦ dslope f u (γ t)) = gw := funext fun u ↦ dslope_comm f u (γ t)
        rw [hgw_eq]
        have hgw_diff : DifferentiableOn ℂ gw U :=
          (Complex.differentiableOn_dslope (hU.mem_nhds hwU)).mpr hf
        have hgw_bdd : ∀ u ∈ closedBall z₀ (3 * r), ‖gw u‖ ≤ 2 * M_ball / r := by
          have hdc : DiffContOnCl ℂ gw (ball z₀ (3 * r)) :=
            ⟨hgw_diff.mono (fun u hu ↦ hcl3 (ball_subset_closedBall hu)),
             hgw_diff.continuousOn.mono (by rw [closure_ball z₀ (by positivity)]; exact hcl3)⟩
          have hfr : ∀ u ∈ frontier (ball z₀ (3 * r)), ‖gw u‖ ≤ 2 * M_ball / r := by
            intro u hu
            have hu_sph : u ∈ sphere z₀ (3 * r) := frontier_ball_subset_sphere hu
            have hu_cl : u ∈ closedBall z₀ (3 * r) := sphere_subset_closedBall hu_sph
            have hw_cl : γ t ∈ closedBall z₀ (3 * r) :=
              closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw_ball)
            have hdist_uw : r ≤ ‖u - γ t‖ := by
              have h1 : ‖u - z₀‖ = 3 * r := by simpa [Metric.mem_sphere, dist_eq_norm] using hu_sph
              have h2 : ‖γ t - z₀‖ < 2 * r := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
              have htri : ‖u - z₀‖ ≤ ‖u - γ t‖ + ‖γ t - z₀‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (u - γ t) (γ t - z₀)
              linarith
            have hne_uw : u ≠ γ t := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hr hdist_uw))
            rw [show gw u = (f u - f (γ t)) / (u - γ t) by
              simp [gw, dslope_of_ne f hne_uw, slope_def_field]]
            rw [norm_div]
            refine div_le_div₀ (by positivity) ?_ hr hdist_uw
            calc ‖f u - f (γ t)‖ ≤ ‖f u‖ + ‖f (γ t)‖ := norm_sub_le _ _
              _ ≤ M_ball + M_ball := add_le_add (hM_ball u hu_cl) (hM_ball (γ t) hw_cl)
              _ = 2 * M_ball := by ring
          intro u hu
          have hu_cl : u ∈ closure (ball z₀ (3 * r)) := by rwa [closure_ball z₀ (by positivity)]
          exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfr hu_cl
        -- Second maximum modulus on ball z r for dslope gw z
        have hcl_zr : closedBall z r ⊆ closedBall z₀ (3 * r) := by
          intro u hu
          rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
          have hz_d : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have htri : ‖u - z₀‖ ≤ ‖u - z‖ + ‖z - z₀‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (u - z) (z - z₀)
          linarith
        have hdgw_diff : DifferentiableOn ℂ (dslope gw z) U :=
          (Complex.differentiableOn_dslope (hU.mem_nhds hzU)).mpr hgw_diff
        have hdc2 : DiffContOnCl ℂ (dslope gw z) (ball z r) :=
          ⟨hdgw_diff.mono (fun u hu ↦ hcl3 (hcl_zr (ball_subset_closedBall hu))),
           hdgw_diff.continuousOn.mono (by rw [closure_ball z hr.ne']; exact hcl_zr.trans hcl3)⟩
        have hfr2 : ∀ u ∈ frontier (ball z r), ‖dslope gw z u‖ ≤ 4 * M_ball / r ^ 2 := by
          intro u hu
          have hu_sph : u ∈ sphere z r := frontier_ball_subset_sphere hu
          have hu_dist : ‖u - z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hu_sph
          have hne_uz : u ≠ z := sub_ne_zero.mp (norm_pos_iff.mp (by rw [hu_dist]; exact hr))
          rw [dslope_of_ne gw hne_uz, slope_def_field, norm_div, hu_dist]
          have hnum : ‖gw u - gw z‖ ≤ 4 * M_ball / r := by
            calc ‖gw u - gw z‖ ≤ ‖gw u‖ + ‖gw z‖ := norm_sub_le _ _
              _ ≤ 2 * M_ball / r + 2 * M_ball / r :=
                add_le_add (hgw_bdd u (hcl_zr (sphere_subset_closedBall hu_sph)))
                  (hgw_bdd z (hcl_zr (mem_closedBall_self hr.le)))
              _ = 4 * M_ball / r := by ring
          calc ‖gw u - gw z‖ / r ≤ (4 * M_ball / r) / r := div_le_div_of_nonneg_right hnum hr.le
            _ = 4 * M_ball / r ^ 2 := by field_simp [hr.ne']
        have hz_cl : z ∈ closure (ball z r) := by
          rw [closure_ball z hr.ne']; exact mem_closedBall_self hr.le
        have hres := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc2 hfr2 hz_cl
        simpa [dslope_same] using hres
      · -- Case A: γ t ∉ ball z₀ (2 * r). Then ‖γ t - z‖ ≥ r.
        refine le_trans ?_ (le_max_left _ _)
        have hdist_wz : r ≤ ‖γ t - z‖ := by
          have h1 : 2 * r ≤ ‖γ t - z₀‖ := by
            simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hw_ball
          have h2 : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have htri : ‖γ t - z₀‖ ≤ ‖γ t - z‖ + ‖z - z₀‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (γ t - z) (z - z₀)
          linarith
        have hne_wz : γ t ≠ z := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hr hdist_wz))
        rw [hderiv_ne z hzU (γ t) hwU hne_wz]
        have h1 : ‖(f (γ t) - f z) / (γ t - z) ^ 2‖ ≤ 2 * max M_fγ M_ball / r ^ 2 := by
          rw [norm_div, norm_pow]
          refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos hr) (by nlinarith)
          have hfz : ‖f z‖ ≤ M_ball :=
            hM_ball z (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
          calc ‖f (γ t) - f z‖ ≤ ‖f (γ t)‖ + ‖f z‖ := norm_sub_le _ _
            _ ≤ max M_fγ M_ball + max M_fγ M_ball :=
              add_le_add ((hM_fγ t ht').trans (le_max_left _ _)) (hfz.trans (le_max_right _ _))
            _ = 2 * max M_fγ M_ball := by ring
        have h2 : ‖deriv f z / (γ t - z)‖ ≤ M_f' / r := by
          rw [norm_div]
          exact div_le_div₀ hM_f'_nn (hM_f' z (ball_subset_closedBall hz)) hr hdist_wz
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hF_deriv : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        ∀ z ∈ ball z₀ r, HasDerivAt (fun u ↦ F u t) (F' z t) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hzU : z ∈ U := hcl3 (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
      have hwU : γ t ∈ U := hmaps ⟨t, ht', rfl⟩
      have hdiff_d : DifferentiableOn ℂ (fun u ↦ dslope f u (γ t)) U := by
        have heq : (fun u ↦ dslope f u (γ t)) = dslope f (γ t) :=
          funext fun u ↦ dslope_comm f u (γ t)
        rw [heq]
        exact (Complex.differentiableOn_dslope (hU.mem_nhds hwU)).mpr hf
      exact ((hdiff_d.differentiableAt (hU.mem_nhds hzU)).hasDerivAt).mul_const (deriv γ t)
    have hdiff_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hr)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr) hF_meas)
      hF_int hF'_meas hF'_bound (integrable_const _) hF_deriv).2
    have hEq : (fun z ↦ ∫ t in Ioc (0 : ℝ) 1, F z t) = h₁ := by
      ext z; simp [h₁, F, intervalIntegral.integral_of_le zero_le_one]
    rw [hEq] at hdiff_int
    exact hdiff_int.differentiableAt.differentiableWithinAt
  -- H is entire
  have hH_entire : Differentiable ℂ H := by
    intro z
    by_cases hzU : z ∈ U
    · exact (hh₁_diff.differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hzU) hH_eq_h₁)
    · have hzW : z ∈ W := ⟨fun hm ↦ hzU (hmaps hm), hwind0 z hzU⟩
      exact (hh₂_diff.differentiableAt (hW_open.mem_nhds hzW)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW_open.mem_nhds hzW) hH_eq_h₂)
  -- Bound on H for large ‖z‖
  obtain ⟨M_γ, hM_γ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont
  have hM_γ_nn : 0 ≤ M_γ := le_trans (norm_nonneg _) (hM_γ 0 ⟨le_rfl, zero_le_one⟩)
  have hH_large : ∀ z : ℂ, M_γ + 1 ≤ ‖z‖ → ‖H z‖ ≤ M_fγ * M_dγ / (‖z‖ - M_γ) := by
    intro z hz
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z := fun t ht heq ↦ by
      have h1 := hM_γ t ht; rw [heq] at h1; linarith
    have hlw0 : loopWind γ z = 0 :=
      loopWind_eq_zero_of_norm_gt hγ_cont hclosed (fun t ht ↦ lt_of_le_of_lt (hM_γ t ht) (by linarith))
    have hzW : z ∈ W := ⟨fun ⟨t, ht, h⟩ ↦ hne t ht h, hlw0⟩
    rw [hH_eq_h₂ z hzW]
    have hdenom_pos : 0 < ‖z‖ - M_γ := by linarith
    have hbound_int : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖(f (γ t) / (γ t - z)) * deriv γ t‖ ≤ M_fγ * M_dγ / (‖z‖ - M_γ) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hdist : ‖z‖ - M_γ ≤ ‖γ t - z‖ := by
        have h1 : ‖z‖ ≤ ‖γ t‖ + ‖γ t - z‖ := by
          have : z = γ t + (-(γ t - z)) := by ring
          calc ‖z‖ = ‖γ t + -(γ t - z)‖ := by rw [← this]
            _ ≤ ‖γ t‖ + ‖-(γ t - z)‖ := norm_add_le _ _
            _ = ‖γ t‖ + ‖γ t - z‖ := by rw [norm_neg]
        linarith [hM_γ t ht']
      rw [norm_mul, norm_div]
      calc ‖f (γ t)‖ / ‖γ t - z‖ * ‖deriv γ t‖
          ≤ (M_fγ / (‖z‖ - M_γ)) * M_dγ :=
            mul_le_mul (div_le_div₀ hM_fγ_nn (hM_fγ t ht') hdenom_pos hdist)
              (hM_dγ t ht') (norm_nonneg _) (by positivity)
        _ = M_fγ * M_dγ / (‖z‖ - M_γ) := by ring
    have hres := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M_fγ * M_dγ / (‖z‖ - M_γ))
      (fun t ht ↦ hbound_int t (by simpa [uIoc_of_le zero_le_one] using ht))
    simpa [h₂] using hres
  -- H is bounded on all of ℂ
  have hH_bdd : Bornology.IsBounded (Set.range H) := by
    obtain ⟨M_in, hM_in⟩ := (isCompact_closedBall (0 : ℂ) (M_γ + 1)).exists_bound_of_continuousOn
      hH_entire.continuous.continuousOn
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨max M_in (M_fγ * M_dγ), ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : ‖z‖ ≤ M_γ + 1
    · exact (hM_in z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).trans
        (le_max_left _ _)
    · push Not at hz
      have h1 := hH_large z hz.le
      have hge1 : 1 ≤ ‖z‖ - M_γ := by linarith
      have h2 : M_fγ * M_dγ / (‖z‖ - M_γ) ≤ M_fγ * M_dγ :=
        div_le_self (by positivity) hge1
      exact (h1.trans h2).trans (le_max_right _ _)
  -- By Liouville's theorem, H is constant; since H(z) → 0 as ‖z‖ → ∞, H ≡ 0.
  intro z
  have hconst : ∀ w : ℂ, H z = H w := fun w ↦
    hH_entire.apply_eq_apply_of_bounded hH_bdd z w
  by_contra hne0
  have hpos : 0 < ‖H z‖ := norm_pos_iff.mpr hne0
  let R_big : ℝ := M_γ + 1 + M_fγ * M_dγ / ‖H z‖ + 1
  let w_big : ℂ := (R_big : ℂ)
  have hdiv_nn : 0 ≤ M_fγ * M_dγ / ‖H z‖ := div_nonneg (mul_nonneg hM_fγ_nn hM_dγ_nn) hpos.le
  have hw_norm : ‖w_big‖ = R_big := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [R_big]; linarith)]
  have hle := hH_large w_big (by rw [hw_norm]; dsimp [R_big]; linarith)
  rw [← hconst w_big, hw_norm] at hle
  have hdenom : 0 < R_big - M_γ := by dsimp [R_big]; linarith
  have hmul := (le_div_iff₀ hdenom).mp hle
  have hgt : M_fγ * M_dγ < ‖H z‖ * (R_big - M_γ) := by
    have heq : ‖H z‖ * (R_big - M_γ) = ‖H z‖ * 2 + M_fγ * M_dγ := by
      dsimp [R_big]; field_simp [hpos.ne']; ring
    linarith
  linarith

open Classical in
/-- **Dixon's homological Cauchy theorem**: if U ⊆ ℂ is open, f is holomorphic on U,
γ is a C¹ closed curve in U, and loopWind γ z = 0 for every z ∈ Uᶜ, then
∫ t in 0..1, f (γ t) * deriv γ t = 0. -/
public theorem integral_holomorphic_comp_curve_eq_zero {U : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hmaps : γ '' Icc (0 : ℝ) 1 ⊆ U)
    (hclosed : γ 0 = γ 1)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t)
    (hcont_d : ContinuousOn (deriv γ) (Icc (0 : ℝ) 1))
    (hwind0 : ∀ z ∈ Uᶜ, loopWind γ z = 0) :
    (∫ t in (0 : ℝ)..1, f (γ t) * deriv γ t) = 0 := by
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  let z₀ : ℂ := ((M + 2 : ℝ) : ℂ)
  have hz₀_norm : ‖z₀‖ = M + 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z₀ := fun t ht heq ↦ by
    have h1 := hM t ht; rw [heq, hz₀_norm] at h1; linarith
  let F : ℂ → ℂ := fun w ↦ (w - z₀) * f w
  have hF_diff : DifferentiableOn ℂ F U :=
    (differentiableOn_id.sub (differentiableOn_const z₀)).mul hf
  have hzero := dixon_entire_eq_zero hU hF_diff hmaps hclosed hdiff hcont_d hwind0 z₀
  by_cases hz₀U : z₀ ∈ U
  · have hzero' : (∫ t in (0 : ℝ)..1, dslope F z₀ (γ t) * deriv γ t) = 0 := by
      simpa [hz₀U] using hzero
    have hcongr : ∀ t ∈ Icc (0 : ℝ) 1, dslope F z₀ (γ t) * deriv γ t = f (γ t) * deriv γ t := by
      intro t ht
      rw [dslope_of_ne F (hne t ht), slope_def_field]
      have hne_t : γ t - z₀ ≠ 0 := sub_ne_zero.mpr (hne t ht)
      simp only [F, sub_self, zero_mul, sub_zero]
      field_simp [hne_t]
    rw [← intervalIntegral.integral_congr (fun t ht ↦
      hcongr t (by simpa [uIcc_of_le zero_le_one] using ht))]
    exact hzero'
  · have hzero' : (∫ t in (0 : ℝ)..1, (F (γ t) / (γ t - z₀)) * deriv γ t) = 0 := by
      simpa [hz₀U] using hzero
    have hcongr : ∀ t ∈ Icc (0 : ℝ) 1, (F (γ t) / (γ t - z₀)) * deriv γ t = f (γ t) * deriv γ t := by
      intro t ht
      have hne_t : γ t - z₀ ≠ 0 := sub_ne_zero.mpr (hne t ht)
      simp only [F]
      field_simp [hne_t]
    rw [← intervalIntegral.integral_congr (fun t ht ↦
      hcongr t (by simpa [uIcc_of_le zero_le_one] using ht))]
    exact hzero'

/-! ### 3. Univalent holomorphic pullback preserves loopWind -/

/-- **Holomorphic invariance of winding number on domains with connected complement**:
if U ⊆ ℂ is open, bounded, and IsConnected Uᶜ, h is holomorphic and injective on U with
deriv h w₀ ≠ 0 at w₀ ∈ U, and γ is a C¹ closed curve in U \ {w₀}, then
loopWind (h ∘ γ) (h w₀) = loopWind γ w₀. -/
public theorem loopWind_comp_of_holomorphic_injOn {U : Set ℂ} {h : ℂ → ℂ} {w₀ : ℂ} {γ : ℝ → ℂ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hUc_conn : IsConnected Uᶜ)
    (hh : DifferentiableOn ℂ h U) (hh_inj : InjOn h U)
    (hw₀ : w₀ ∈ U) (hh'_ne : deriv h w₀ ≠ 0)
    (hmaps : γ '' Icc (0 : ℝ) 1 ⊆ U)
    (hclosed : γ 0 = γ 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ w₀)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t)
    (hcont_d : ContinuousOn (deriv γ) (Icc (0 : ℝ) 1)) :
    loopWind (h ∘ γ) (h w₀) = loopWind γ w₀ := by
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt
  -- Every z ∈ Uᶜ has loopWind γ z = 0
  have hwind0 : ∀ z ∈ Uᶜ, loopWind γ z = 0 := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hU_bdd
    let z₁ : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
    have hz₁_norm : ‖z₁‖ = max R 0 + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hz₁_compl : z₁ ∈ Uᶜ := by
      intro hz₁U
      have h1 := hR hz₁U
      rw [Metric.mem_closedBall, dist_zero_right, hz₁_norm] at h1
      linarith [le_max_left R 0]
    have hlw₁ : loopWind γ z₁ = 0 := by
      refine loopWind_eq_zero_of_norm_gt hγ_cont hclosed (fun t ht ↦ ?_)
      have h1 := hR (hmaps ⟨t, ht, rfl⟩)
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      rw [hz₁_norm]
      linarith [le_max_left R 0]
    intro z hz
    have hsub : Uᶜ ⊆ (γ '' Icc (0 : ℝ) 1)ᶜ := Set.compl_subset_compl.mpr hmaps
    rw [loopWind_eq_of_isPreconnected hγ_cont hclosed hsub hUc_conn.isPreconnected hz hz₁_compl]
    exact hlw₁
  -- q := dslope h w₀ is holomorphic and non-vanishing on U
  let q : ℂ → ℂ := dslope h w₀
  have hq_diff : DifferentiableOn ℂ q U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds hw₀)).mpr hh
  have hq_ne : ∀ w ∈ U, q w ≠ 0 := by
    intro w hw
    by_cases hww : w = w₀
    · subst hww; simpa [q, dslope_same] using hh'_ne
    · rw [show q w = (h w - h w₀) / (w - w₀) by simp [q, dslope_of_ne h hww, slope_def_field]]
      exact div_ne_zero (sub_ne_zero.mpr (fun heq ↦ hww (hh_inj hw hw₀ heq))) (sub_ne_zero.mpr hww)
  -- f := deriv q / q is holomorphic on U
  let f : ℂ → ℂ := fun w ↦ deriv q w / q w
  have hf_diff : DifferentiableOn ℂ f U :=
    (hq_diff.deriv hU_open).div hq_diff hq_ne
  -- By Dixon's Cauchy theorem, ∫₀¹ f(γ t) γ'(t) dt = 0
  have hint0 : (∫ t in (0 : ℝ)..1, f (γ t) * deriv γ t) = 0 :=
    integral_holomorphic_comp_curve_eq_zero hU_open hf_diff hmaps hclosed hdiff hcont_d hwind0
  -- Hence loopWind (q ∘ γ) 0 = 0
  have hqγ_diff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (q ∘ γ) (deriv q (γ t) * deriv γ t) t := by
    intro t ht
    have hqt : HasDerivAt q (deriv q (γ t)) (γ t) :=
      (hq_diff.differentiableAt (hU_open.mem_nhds (hmaps ⟨t, ht, rfl⟩))).hasDerivAt
    simpa [smul_eq_mul, mul_comm] using hqt.scomp t (hdiff t ht)
  have hqγ_deriv_eq : ∀ t ∈ Icc (0 : ℝ) 1, deriv (q ∘ γ) t = deriv q (γ t) * deriv γ t :=
    fun t ht ↦ (hqγ_diff t ht).deriv
  have hqγ_cont_d : ContinuousOn (deriv (q ∘ γ)) (Icc (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun t ↦ deriv q (γ t) * deriv γ t) (Icc (0 : ℝ) 1) :=
      ((hq_diff.deriv hU_open).continuousOn.comp hγ_cont (fun t ht ↦ hmaps ⟨t, ht, rfl⟩)).mul hcont_d
    exact hcont.congr hqγ_deriv_eq
  have hqγ_int := integral_deriv_div_sub_eq_loopWind (γ := q ∘ γ) (w := 0)
    (by simp [hclosed])
    (fun t ht ↦ hq_ne (γ t) (hmaps ⟨t, ht, rfl⟩))
    (fun t ht ↦ by rw [hqγ_deriv_eq t ht]; exact hqγ_diff t ht)
    hqγ_cont_d
  have hqγ_int_eq : (∫ t in (0 : ℝ)..1, deriv (q ∘ γ) t / ((q ∘ γ) t - 0)) =
      (∫ t in (0 : ℝ)..1, f (γ t) * deriv γ t) := by
    refine intervalIntegral.integral_congr (fun t ht ↦ ?_)
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
    rw [hqγ_deriv_eq t ht']
    simp only [Function.comp_def, sub_zero, f]
    ring
  have hlw_q : loopWind (q ∘ γ) 0 = 0 := by
    have h0 : ((loopWind (q ∘ γ) 0 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) = 0 := by
      rw [← hqγ_int, hqγ_int_eq, hint0]
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact_mod_cast (mul_eq_zero.mp h0).resolve_right h2piI
  -- Now h(γ t) - h(w₀) = q(γ t) * (γ t - w₀)
  have hprod : ∀ t ∈ Icc (0 : ℝ) 1, h (γ t) - h w₀ = (q ∘ γ) t * (γ t - w₀) := by
    intro t ht
    have hne_t : γ t ≠ w₀ := hne t ht
    simp only [Function.comp_def, q, dslope_of_ne h hne_t, slope_def_field]
    have hne_sub : γ t - w₀ ≠ 0 := sub_ne_zero.mpr hne_t
    field_simp [hne_sub]
  have hqγ_cont : ContinuousOn (q ∘ γ) (Icc (0 : ℝ) 1) :=
    hq_diff.continuousOn.comp hγ_cont (fun t ht ↦ hmaps ⟨t, ht, rfl⟩)
  have hhγ_cont : ContinuousOn (h ∘ γ) (Icc (0 : ℝ) 1) :=
    hh.continuousOn.comp hγ_cont (fun t ht ↦ hmaps ⟨t, ht, rfl⟩)
  have hhγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, (h ∘ γ) t ≠ h w₀ := fun t ht heq ↦
    hne t ht (hh_inj (hmaps ⟨t, ht, rfl⟩) hw₀ heq)
  -- Compare loopWind (h ∘ γ) (h w₀) with loopWind (fun t ↦ (q ∘ γ) t * (γ t - w₀)) 0
  have hlw_shift : ∀ (α : ℝ → ℂ) (a : ℂ),
      ContinuousOn α (Icc (0 : ℝ) 1) → α 0 = α 1 → (∀ t ∈ Icc (0 : ℝ) 1, α t ≠ a) →
      loopWind α a = loopWind (fun t ↦ α t - a) 0 := by
    intro α a hα_c hα_cl hα_ne
    obtain ⟨L, hL_c, hL_e⟩ := exists_continuousOn_exp_lift (hα_c.sub continuousOn_const)
      (fun t ht ↦ sub_ne_zero.mpr (hα_ne t ht))
    have h1 := loopWind_spec hα_c hα_cl hα_ne hL_c hL_e
    exact (loopWind_eq_of_lift (hα_c.sub continuousOn_const) (by simp [hα_cl])
      (fun t ht ↦ sub_ne_zero.mpr (hα_ne t ht)) hL_c (fun t ht ↦ by simpa using hL_e t ht) h1).symm
  have hγ_sub_cont : ContinuousOn (fun t ↦ γ t - w₀) (Icc (0 : ℝ) 1) :=
    hγ_cont.sub continuousOn_const
  have hlw_congr : loopWind (fun t ↦ (h ∘ γ) t - h w₀) 0 =
      loopWind (fun t ↦ (q ∘ γ) t * (γ t - w₀)) 0 := by
    obtain ⟨L, hL_c, hL_e⟩ := exists_continuousOn_exp_lift
      (hhγ_cont.sub continuousOn_const) (fun t ht ↦ sub_ne_zero.mpr (hhγ_ne t ht))
    have h1 := loopWind_spec (hhγ_cont.sub continuousOn_const)
      (by simp [hclosed])
      (fun t ht ↦ sub_ne_zero.mpr (hhγ_ne t ht)) hL_c (fun t ht ↦ by simpa using hL_e t ht)
    exact (loopWind_eq_of_lift (hqγ_cont.mul hγ_sub_cont)
      (by simp [hclosed])
      (fun t ht ↦ mul_ne_zero (hq_ne (γ t) (hmaps ⟨t, ht, rfl⟩)) (sub_ne_zero.mpr (hne t ht)))
      hL_c (fun t ht ↦ by simpa [hprod t ht] using hL_e t ht) h1).symm
  have hmul_lw := loopWind_mul_zero hqγ_cont (by simp [hclosed])
    (fun t ht ↦ hq_ne (γ t) (hmaps ⟨t, ht, rfl⟩))
    hγ_sub_cont (by simp [hclosed])
    (fun t ht ↦ sub_ne_zero.mpr (hne t ht))
  rw [hlw_shift (h ∘ γ) (h w₀) hhγ_cont (by simp [hclosed]) hhγ_ne,
    hlw_congr, hmul_lw, hlw_q, zero_add, ← hlw_shift γ w₀ hγ_cont hclosed hne]

/-! ### 4. Discharging the pullback odd-winding hypothesis in the principal nest -/

/-- **Unconditional winding preservation for the canonical principal-nest pullback**:
for any C¹ closed curve γ'' in Y_k \ closure Y_{k+1}, its canonical pullback by
(quad c)^[r_{k+1} - 1] on quad c '' I_open has winding number around c equal to
loopWind γ'' 0. -/
public theorem loopWind_invFunOn_iter_quad_eq
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 1))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {γ'' : ℝ → ℂ}
    (hmaps : ∀ t ∈ Icc (0 : ℝ) 1, γ'' t ∈
      yoccozPrincipalPiece c angles R d₀ k \
        closure (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    (hclosed : γ'' 0 = γ'' 1)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ'' (deriv γ'' t) t)
    (hcont_d : ContinuousOn (deriv γ'') (Icc (0 : ℝ) 1)) :
    loopWind (Function.invFunOn ((quad c)^[yoccozPrincipalReturnTime c angles R d₀ (k + 1) - 1])
      (quad c '' (yoccozPrincipalSubpiece c angles R d₀ k \
        closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) ∘ γ'') c =
      loopWind γ'' 0 := by
  set U_k := yoccozPrincipalSubpiece c angles R d₀ k
  set Y_k := yoccozPrincipalPiece c angles R d₀ k
  set Y_1 := yoccozPrincipalPiece c angles R d₀ (k + 1)
  set Y_2 := yoccozPrincipalPiece c angles R d₀ (k + 2)
  set I_open := U_k \ closure Y_2
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  set g : ℂ → ℂ := (quad c)^[r1 - 1]
  have hr1_pos : 1 ≤ r1 := returnTime_pos hrec_succ
  have hcomp_g : ∀ z, g (quad c z) = (quad c)^[r1] z := fun z ↦ by
    have hr' : r1 = (r1 - 1) + 1 := by omega
    conv_rhs => rw [hr', Function.iterate_succ_apply]
  have hV_open : IsOpen (quad c '' U_k) :=
    isOpen_image_quad c (isOpen_yoccozPrincipalSubpiece h hang R d₀ k)
  have hV_img : g '' (quad c '' U_k) = Y_k := by
    rw [← Set.image_comp]
    have hcomp_fn : g ∘ quad c = (quad c)^[r1] := funext hcomp_g
    rw [hcomp_fn]
    exact image_iter_quad_yoccozPrincipalSubpiece h hang hsq hR hcut hrec_succ
  have hg_inj : InjOn g (quad c '' U_k) :=
    injOn_iter_quad_image_yoccozPrincipalSubpiece h hang hsq hR hcut hrec_succ
  have hg_deriv : ∀ w ∈ quad c '' U_k, HasDerivAt g (deriv g w) w := fun w _ ↦ by
    have hd := hasDerivAt_iter_quad c (r1 - 1) w
    simpa [g, hd.deriv] using hd
  have hg'_ne : ∀ w ∈ quad c '' U_k, deriv g w ≠ 0 := by
    rintro w ⟨z, hzU, rfl⟩
    refine deriv_iter_quad_ne_zero_of_orbit_ne_zero fun j hj ↦ ?_
    have hiter : (quad c)^[j] (quad c z) = (quad c)^[j + 1] z := (Function.iterate_succ_apply _ _ _).symm
    rw [hiter]
    exact zero_not_mem_iter_yoccozPrincipalSubpiece hcut hrec_succ (by omega) (by omega) hzU
  let h_inv : ℂ → ℂ := Function.invFunOn g (quad c '' U_k)
  have hh_deriv : ∀ y ∈ Y_k, HasDerivAt h_inv (deriv g (h_inv y))⁻¹ y := fun y hy ↦ by
    have hy' : y ∈ g '' (quad c '' U_k) := hV_img.symm ▸ hy
    exact hasDerivAt_invFunOn_of_open_holomorphic_inj hV_open hg_deriv hg_inj hg'_ne hy'
  have hh_diff : DifferentiableOn ℂ h_inv Y_k := fun y hy ↦
    (hh_deriv y hy).differentiableAt.differentiableWithinAt
  have hh_inj : InjOn h_inv Y_k := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' : y₁ ∈ g '' (quad c '' U_k) := hV_img.symm ▸ hy₁
    have hy₂' : y₂ ∈ g '' (quad c '' U_k) := hV_img.symm ▸ hy₂
    have h1 : g (h_inv y₁) = y₁ := Function.invFunOn_eq hy₁'
    have h2 : g (h_inv y₂) = y₂ := Function.invFunOn_eq hy₂'
    rw [← h1, ← h2, heq]
  have h0_sub : (0 : ℂ) ∈ U_k :=
    yoccozPrincipalPiece_succ_succ_subset_subpiece c angles R d₀ k h0_succ2
  have hc_mem : c ∈ quad c '' U_k := ⟨0, h0_sub, by simp [quad]⟩
  set w₀ : ℂ := (quad c)^[r1] 0
  have hgc : g c = w₀ := by
    have : quad c 0 = c := by simp [quad]
    rw [← this, hcomp_g]
  have hw₀_Y1 : w₀ ∈ Y_1 := firstReturn_mem hrec_succ
  have hw₀_Yk : w₀ ∈ Y_k := principalPiece_antitone _ _ _ _ _ (Nat.le_succ k) hw₀_Y1
  have hh_w0 : h_inv w₀ = c := by
    have h1 : h_inv (g c) = c := hg_inj (Function.invFunOn_mem ⟨c, hc_mem, rfl⟩) hc_mem
      (Function.invFunOn_eq ⟨c, hc_mem, rfl⟩)
    rwa [hgc] at h1
  have hh'_w0 : deriv h_inv w₀ ≠ 0 := by
    rw [(hh_deriv w₀ hw₀_Yk).deriv, hh_w0]
    exact inv_ne_zero (hg'_ne c hc_mem)
  -- Compare invFunOn g (quad c '' I_open) and h_inv on γ'' '' [0, 1]
  have hcov := sdiff_closure_subset_image_iter_quad_yoccozInnerSubannulus
    h hang hsq hR hcut h0_succ2 hrec_succ
  have hinv_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      Function.invFunOn g (quad c '' I_open) (γ'' t) = h_inv (γ'' t) := by
    intro t ht
    have hmem_img : γ'' t ∈ g '' (quad c '' I_open) := by
      rw [← Set.image_comp, show g ∘ quad c = (quad c)^[r1] from funext hcomp_g]
      exact hcov (hmaps t ht)
    have h1_mem : Function.invFunOn g (quad c '' I_open) (γ'' t) ∈ quad c '' U_k :=
      Set.image_mono sdiff_subset (Function.invFunOn_mem hmem_img)
    have h1_eq : g (Function.invFunOn g (quad c '' I_open) (γ'' t)) = γ'' t :=
      Function.invFunOn_eq hmem_img
    have hmem_V : γ'' t ∈ g '' (quad c '' U_k) := hV_img.symm ▸ (hmaps t ht).1
    have h2_mem : h_inv (γ'' t) ∈ quad c '' U_k := Function.invFunOn_mem hmem_V
    have h2_eq : g (h_inv (γ'' t)) = γ'' t := Function.invFunOn_eq hmem_V
    exact hg_inj h1_mem h2_mem (h1_eq.trans h2_eq.symm)
  have hγ''_cont : ContinuousOn γ'' (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt
  -- loopWind agrees for curves equal on [0, 1]
  have hlw_congr : loopWind (Function.invFunOn g (quad c '' I_open) ∘ γ'') c =
      loopWind (h_inv ∘ γ'') c := by
    have hhγ_cont : ContinuousOn (h_inv ∘ γ'') (Icc (0 : ℝ) 1) :=
      hh_diff.continuousOn.comp hγ''_cont (fun t ht ↦ (hmaps t ht).1)
    have hhγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, (h_inv ∘ γ'') t ≠ c := by
      intro t ht heq
      have : γ'' t = w₀ := hh_inj (hmaps t ht).1 hw₀_Yk (heq.trans hh_w0.symm)
      exact (hmaps t ht).2 (this ▸ subset_closure hw₀_Y1)
    obtain ⟨L, hL_c, hL_e⟩ := exists_continuousOn_exp_lift (hhγ_cont.sub continuousOn_const)
      (fun t ht ↦ sub_ne_zero.mpr (hhγ_ne t ht))
    have hspec := loopWind_spec hhγ_cont (by simp [hclosed]) hhγ_ne hL_c hL_e
    refine loopWind_eq_of_lift
      (hhγ_cont.congr (fun t ht ↦ hinv_eq t ht))
      (by simp [hclosed])
      (fun t ht ↦ by rw [hinv_eq t ht]; exact hhγ_ne t ht)
      hL_c
      (fun t ht ↦ by simpa [hinv_eq t ht] using hL_e t ht)
      hspec
  rw [hlw_congr, ← hh_w0]
  -- Apply loopWind_comp_of_holomorphic_injOn on Y_k
  have hYk_open : IsOpen Y_k := isOpen_yoccozPiece h hang R _ 0
  have hYk_bdd : Bornology.IsBounded Y_k :=
    (isBounded_equipotentialDomain c R).subset (yoccozPiece_subset_equipotentialDomain c angles R _ 0)
  have hYkc_conn : IsConnected Y_kᶜ := isConnected_compl_yoccozPiece h hang hR _ 0
  have hcomp_lw := loopWind_comp_of_holomorphic_injOn hYk_open hYk_bdd hYkc_conn
    hh_diff hh_inj hw₀_Yk hh'_w0
    (fun _ ⟨t, ht, h⟩ ↦ h ▸ (hmaps t ht).1)
    hclosed
    (fun t ht heq ↦ (hmaps t ht).2 (heq ▸ subset_closure hw₀_Y1))
    hdiff hcont_d
  rw [hcomp_lw]
  -- Finally, loopWind γ'' w₀ = loopWind γ'' 0 since 0, w₀ ∈ Y_1 and Y_1 is connected and disjoint from γ''
  have hY1_conn : IsConnected Y_1 :=
    ⟨⟨0, h0_succ⟩, isPreconnected_connectedComponentIn⟩
  have hdisj : Y_1 ⊆ (γ'' '' Icc (0 : ℝ) 1)ᶜ := by
    intro w hw ⟨t, ht, hwt⟩
    exact (hmaps t ht).2 (hwt ▸ subset_closure hw)
  exact loopWind_eq_of_isPreconnected hγ''_cont hclosed hdisj hY1_conn.isPreconnected hw₀_Y1 h0_succ

/-! ### 5. Unconditional two-term principal-nest modulus recurrences on oddWindingCurves -/

/-- **Unconditional two-term principal-nest modulus recurrence (enclosingCurves RHS)**:
discharges the pullback odd-winding assumption of
two_mul_outer_add_prev_annulus_le_two_mul_succ_of_odd_winding completely! -/
public theorem two_mul_outer_add_prev_annulus_le_two_mul_succ_oddWinding
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 1))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1)))
    {Γ_out : Set (ℝ → ℂ)}
    (hΓ_out : Γ_out ⊆ enclosingCurves
      (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
      (yoccozPrincipalSubpiece c angles R d₀ k)) :
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \ yoccozPrincipalSubpiece c angles R d₀ k)
        Γ_out +
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 1)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ k \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 1))) 0) ≤
    2 * curveModulus (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
      (enclosingCurves (yoccozPrincipalAnnulus c angles R d₀ (k + 1))
        (yoccozPrincipalPiece c angles R d₀ (k + 2))) := by
  refine two_mul_outer_add_prev_annulus_le_two_mul_succ_of_odd_winding
    h hang hsq hR hcut h0_succ2 hrec_succ hΓ_out ?_
  intro γ'' hγ''
  refine ⟨hγ''.periodic, hγ''.maps_to, hγ''.hasDeriv, hγ''.contDeriv, ?_⟩
  have hcl : γ'' 0 = γ'' 1 := by simpa using (hγ''.periodic 0).symm
  rw [loopWind_invFunOn_iter_quad_eq h hang hsq hR hcut h0_succ h0_succ2 hrec_succ
    (fun t _ ↦ hγ''.maps_to t) hcl (fun t _ ↦ hγ''.hasDeriv t) hγ''.contDeriv.continuousOn]
  exact hγ''.oddWind

/-- **Self-closing unconditional two-term principal-nest modulus recurrence on oddWindingCurves**:
both sides use the same oddWindingCurves (Y_k \ closure Y_{k+1}) 0 family, so the recurrence
2 * M_out(k) + M(k) ≤ 2 * M(k + 1) iterates directly across levels k. -/
public theorem two_mul_outer_add_prev_annulus_le_two_mul_succ_oddWinding_closed
    {c : ℂ} {angles : Finset ℂ} (h : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (hsq : ∀ w ∈ angles, w ^ 2 ∈ angles) {R : ℝ} (hR : 0 < R) {d₀ k : ℕ}
    (hcut : (0 : ℂ) ∈ yoccozCut c angles R
      (yoccozPrincipalDepth c angles R d₀ k + yoccozPrincipalReturnTime c angles R d₀ (k + 1)))
    (h0_succ : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 1))
    (h0_succ2 : (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ (k + 2))
    (hrec_succ : (0 : ℂ) ∈ returnDomain (quad c) (yoccozPrincipalPiece c angles R d₀ (k + 1))) :
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          (yoccozPrincipalSubpiece c angles R d₀ k ∪
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2))))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \
            (yoccozPrincipalSubpiece c angles R d₀ k ∪
              closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))) 0) +
      curveModulus
        (yoccozPrincipalPiece c angles R d₀ k \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 1)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ k \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 1))) 0) ≤
    2 * curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2))) 0) := by
  set U_k := yoccozPrincipalSubpiece c angles R d₀ k
  set Y_k := yoccozPrincipalPiece c angles R d₀ k
  set Y_1 := yoccozPrincipalPiece c angles R d₀ (k + 1)
  set Y_2 := yoccozPrincipalPiece c angles R d₀ (k + 2)
  set A_out := Y_1 \ (U_k ∪ closure Y_2)
  set I_open := U_k \ closure Y_2
  set A_tot := Y_1 \ closure Y_2
  set r1 := yoccozPrincipalReturnTime c angles R d₀ (k + 1)
  set g : ℂ → ℂ := (quad c)^[r1 - 1]
  have hr1_pos : 1 ≤ r1 := returnTime_pos hrec_succ
  have hI_open : IsOpen I_open :=
    (isOpen_yoccozPrincipalSubpiece h hang R d₀ k).sdiff isClosed_closure
  -- 1. Grötzsch superadditivity: M_odd(A_out) + M_odd(I_open) ≤ M_odd(A_tot)
  have hA_out_sub : A_out ⊆ A_tot := fun z hz ↦ ⟨hz.1, fun hcl ↦ hz.2 (Or.inr hcl)⟩
  have hI_sub : I_open ⊆ A_tot := fun z hz ↦
    ⟨yoccozPrincipalSubpiece_subset_succ hrec_succ hz.1, hz.2⟩
  have hdisj : Disjoint A_out I_open :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ hz1.2 (Or.inl hz2.1)
  have hgrotzsch :
      curveModulus A_out (oddWindingCurves A_out 0) +
        curveModulus I_open (oddWindingCurves I_open 0) ≤
      curveModulus A_tot (oddWindingCurves A_tot 0) :=
    grotzsch_add hA_out_sub hI_sub hI_open.measurableSet hdisj
      (oddWindingCurves_mono hA_out_sub) (oddWindingCurves_mono hI_sub)
  -- 2. Pullback by g = (quad c)^[r1 - 1]: M_odd(Y_k \ closure Y_1) ≤ M_odd(quad c '' I_open)
  have hcov := sdiff_closure_subset_image_iter_quad_yoccozInnerSubannulus
    h hang hsq hR hcut h0_succ2 hrec_succ
  have hcomp_g : g ∘ quad c = (quad c)^[r1] := funext fun z ↦ by
    have hr' : r1 = (r1 - 1) + 1 := by omega
    change (quad c)^[r1 - 1] (quad c z) = (quad c)^[r1] z
    conv_rhs => rw [hr', Function.iterate_succ_apply]
  have himg_eq : (quad c)^[r1] '' I_open = g '' (quad c '' I_open) := by
    rw [← Set.image_comp, hcomp_g]
  have hI0 : (0 : ℂ) ∉ I_open := fun h0 ↦ h0.2 (subset_closure h0_succ2)
  have hqI_open : IsOpen (quad c '' I_open) := isOpen_image_quad c hI_open
  have hinj : InjOn g (quad c '' I_open) :=
    (injOn_iter_quad_image_yoccozPrincipalSubpiece h hang hsq hR hcut hrec_succ).mono
      (Set.image_mono sdiff_subset)
  have hg_deriv : ∀ w ∈ quad c '' I_open, HasDerivAt g (deriv g w) w := fun w _ ↦ by
    have hd := hasDerivAt_iter_quad c (r1 - 1) w
    simpa [g, hd.deriv] using hd
  have hg'_ne : ∀ w ∈ quad c '' I_open, deriv g w ≠ 0 := by
    rintro w ⟨z, hzI, rfl⟩
    refine deriv_iter_quad_ne_zero_of_orbit_ne_zero fun j hj ↦ ?_
    have hiter : (quad c)^[j] (quad c z) = (quad c)^[j + 1] z := (Function.iterate_succ_apply _ _ _).symm
    rw [hiter]
    exact zero_not_mem_iter_yoccozPrincipalSubpiece hcut hrec_succ (by omega) (by omega) hzI.1
  have hdg_cont : Continuous (deriv g) := by
    have : deriv g = fun w ↦ ∏ j ∈ Finset.range (r1 - 1), (2 * (quad c)^[j] w) :=
      funext fun w ↦ (hasDerivAt_iter_quad c (r1 - 1) w).deriv
    rw [this]
    exact continuous_iter_quad_deriv c (r1 - 1)
  have hstep1 :
      curveModulus (Y_k \ closure Y_1) (oddWindingCurves (Y_k \ closure Y_1) 0) ≤
        curveModulus (g '' (quad c '' I_open))
          (oddWindingCurves (Y_k \ closure Y_1) 0) :=
    curveModulus_mono (himg_eq ▸ hcov) Subset.rfl
  have hstep2 :
      curveModulus (g '' (quad c '' I_open)) (oddWindingCurves (Y_k \ closure Y_1) 0) ≤
        curveModulus (quad c '' I_open) (oddWindingCurves (quad c '' I_open) c) := by
    refine curveModulus_le_of_holomorphic_inj_lift hqI_open.measurableSet
      hg_deriv hdg_cont.measurable hinj hg'_ne ?_
    intro γ'' hγ''
    let α : ℝ → ℂ := Function.invFunOn g (quad c '' I_open) ∘ γ''
    have hcl : γ'' 0 = γ'' 1 := by simpa using (hγ''.periodic 0).symm
    have hmem_t : ∀ t : ℝ, γ'' t ∈ g '' (quad c '' I_open) := fun t ↦
      himg_eq ▸ hcov (hγ''.maps_to t)
    have hα_maps : ∀ t : ℝ, α t ∈ quad c '' I_open := fun t ↦
      Function.invFunOn_mem (hmem_t t)
    have hα_per : ∀ t : ℝ, α (t + 1) = α t := fun t ↦ by
      simp [α, Function.comp_def, hγ''.periodic t]
    have hα_deriv : ∀ t : ℝ, HasDerivAt α ((deriv g (α t))⁻¹ * deriv γ'' t) t := fun t ↦ by
      have hinv := hasDerivAt_invFunOn_of_open_holomorphic_inj hqI_open hg_deriv hinj hg'_ne
        (hmem_t t)
      have hc := hinv.scomp t (hγ''.hasDeriv t)
      rw [smul_eq_mul, mul_comm] at hc
      exact hc
    have hα_cont : Continuous α :=
      continuous_iff_continuousAt.mpr fun t ↦ (hα_deriv t).continuousAt
    have hα_cont_d : Continuous (deriv α) := by
      have heq : deriv α = fun t ↦ (deriv g (α t))⁻¹ * deriv γ'' t :=
        funext fun t ↦ (hα_deriv t).deriv
      rw [heq]
      exact ((hdg_cont.comp hα_cont).inv₀ (fun t ↦ hg'_ne (α t) (hα_maps t))).mul hγ''.contDeriv
    have hα_odd : Odd (loopWind α c) := by
      rw [loopWind_invFunOn_iter_quad_eq h hang hsq hR hcut h0_succ h0_succ2 hrec_succ
        (fun t _ ↦ hγ''.maps_to t) hcl (fun t _ ↦ hγ''.hasDeriv t) hγ''.contDeriv.continuousOn]
      exact hγ''.oddWind
    refine ⟨α, ⟨hα_per, hα_maps, fun t ↦ by simpa [(hα_deriv t).deriv] using hα_deriv t,
      hα_cont_d, hα_odd⟩, fun t _ ↦ hα_maps t,
      fun t _ ↦ Function.invFunOn_eq (hmem_t t),
      fun t _ ↦ ?_⟩
    have hmul_eq : deriv g (α t) * deriv α t = deriv γ'' t := by
      rw [(hα_deriv t).deriv]
      have hne : deriv g (α t) ≠ 0 := hg'_ne (α t) (hα_maps t)
      field_simp [hne]
    rw [hmul_eq]
    exact hγ''.hasDeriv t
  -- 3. Factor-2 pullback by quad c on oddWindingCurves
  have hI_sym : ∀ z ∈ I_open, -z ∈ I_open := by
    intro z ⟨hzU, hzY⟩
    refine ⟨neg_mem_yoccozPiece_zero h hang hsq (by omega) hzU, fun hnegY ↦ hzY ?_⟩
    have hd2_pos : 1 ≤ yoccozPrincipalDepth c angles R d₀ (k + 2) := by
      have hstep : yoccozPrincipalDepth c angles R d₀ (k + 2) =
          yoccozPrincipalDepth c angles R d₀ (k + 1) + r1 := rfl
      omega
    have hneg_cl : Neg.neg '' closure Y_2 ⊆ closure Y_2 := by
      calc Neg.neg '' closure Y_2 ⊆ closure (Neg.neg '' Y_2) :=
            image_closure_subset_closure_image continuous_neg
        _ ⊆ closure Y_2 := closure_mono (by
            rintro _ ⟨w, hw, rfl⟩
            exact neg_mem_yoccozPiece_zero h hang hsq hd2_pos hw)
    simpa using hneg_cl ⟨-z, hnegY, rfl⟩
  have hstep3 :
      curveModulus (quad c '' I_open) (oddWindingCurves (quad c '' I_open) c) ≤
        2 * curveModulus I_open (oddWindingCurves I_open 0) :=
    curveModulus_quad_oddWindingCurves_le_two_mul hI_open.measurableSet hI0 hI_sym
  -- Combine: 2 * M(A_out) + M(Y_k \ closure Y_1) ≤ 2 * M(A_out) + 2 * M(I_open) ≤ 2 * M(A_tot)
  calc 2 * curveModulus A_out (oddWindingCurves A_out 0) +
          curveModulus (Y_k \ closure Y_1) (oddWindingCurves (Y_k \ closure Y_1) 0)
      ≤ 2 * curveModulus A_out (oddWindingCurves A_out 0) +
          2 * curveModulus I_open (oddWindingCurves I_open 0) :=
        add_le_add le_rfl ((hstep1.trans hstep2).trans hstep3)
    _ = 2 * (curveModulus A_out (oddWindingCurves A_out 0) +
          curveModulus I_open (oddWindingCurves I_open 0)) := by rw [mul_add]
    _ ≤ 2 * curveModulus A_tot (oddWindingCurves A_tot 0) :=
        mul_le_mul_of_nonneg_left hgrotzsch (by norm_num)

/-- **Zero-area conclusion from post-noncentral oddWindingCurves modulus bounds**:
confirms that restricting to oddWindingCurves (Y_k \ closure Y_{k+1}) 0 preserves the
direction needed for volume (⋂ k, yoccozPrincipalPiece c angles R d₀ k) = 0. -/
public theorem volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_oddWinding_modulus
    {c : ℂ} {angles : Finset ℂ} {R : ℝ} {d₀ : ℕ}
    (hshr : Shrinking c) (hang : ∀ w ∈ angles, ‖w‖ = 1)
    (h0 : ∀ k, (0 : ℂ) ∈ yoccozPrincipalPiece c angles R d₀ k)
    (hnc : ∀ N, ∃ k ≥ N,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k)
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hjump : ∀ k,
      ¬IsCentralReturn (quad c) (equipotentialDomain c R) (yoccozBarrier c angles R) d₀ 0 k →
      ENNReal.ofReal m₀ ≤ curveModulus
        (yoccozPrincipalPiece c angles R d₀ (k + 1) \
          closure (yoccozPrincipalPiece c angles R d₀ (k + 2)))
        (oddWindingCurves
          (yoccozPrincipalPiece c angles R d₀ (k + 1) \
            closure (yoccozPrincipalPiece c angles R d₀ (k + 2))) 0)) :
    volume (⋂ k : ℕ, yoccozPrincipalPiece c angles R d₀ k) = 0 := by
  refine volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_modulus
    hshr hang h0 hnc
    (fun k ↦ oddWindingCurves
      (yoccozPrincipalPiece c angles R d₀ k \
        closure (yoccozPrincipalPiece c angles R d₀ (k + 1))) 0)
    ?_ hm₀ ?_
  · intro k
    have hsub : yoccozPrincipalPiece c angles R d₀ k \
        closure (yoccozPrincipalPiece c angles R d₀ (k + 1)) ⊆
        yoccozPrincipalAnnulus c angles R d₀ k := fun z hz ↦
      ⟨hz.1, fun hmem ↦ hz.2 (subset_closure hmem)⟩
    have hconn : IsConnected (yoccozPrincipalPiece c angles R d₀ (k + 1)) :=
      ⟨⟨0, h0 (k + 1)⟩, isPreconnected_connectedComponentIn⟩
    have hdisj : Disjoint (yoccozPrincipalPiece c angles R d₀ (k + 1))
        (yoccozPrincipalAnnulus c angles R d₀ k) :=
      Set.disjoint_left.mpr fun _ hw ha ↦ ha.2 hw
    exact (oddWindingCurves_mono hsub).trans
      (oddWindingCurves_subset_enclosingCurves hconn (h0 (k + 1)) hdisj)
  · intro k hk
    have hsub : yoccozPrincipalPiece c angles R d₀ (k + 1) \
        closure (yoccozPrincipalPiece c angles R d₀ (k + 2)) ⊆
        yoccozPrincipalAnnulus c angles R d₀ (k + 1) := fun z hz ↦
      ⟨hz.1, fun hmem ↦ hz.2 (subset_closure hmem)⟩
    exact (hjump k hk).trans (curveModulus_mono hsub Subset.rfl)

end
end MandelbrotArea.Periods.Parapuzzle
