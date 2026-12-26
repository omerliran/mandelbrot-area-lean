module

public import MLC.StrB

public section

/-! # Uniform derivative control under an inverse quasiconformal change of coordinates -/

open Set Metric Filter Topology MeasureTheory MLC

namespace MandelbrotArea.Kurik

/-- A fixed quasiconformal change of coordinates bounds the derivatives of all
conjugate germs for which the derivative in the new coordinate has norm less
than two. The radii used to obtain this bound may depend on the fixed point. -/
lemma inverse_ratio_for_germs {N : Set ℂ} {h : ℂ → ℂ} {H : ℝ}
    (Q : Gehr.MQc N h H)
    (ori : ∀ᵐ z, z ∈ N → 0 < (fderiv ℝ h z).det) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ (F G : ℂ → ℂ) (x u v : ℂ), x ∈ N →
      HasDerivAt F u x → HasDerivAt G v (h x) →
      F x = x → G (h x) = h x →
      (∀ᶠ z in 𝓝 x, h (F z) = G (h z)) → ‖v‖ < 2 → ‖u‖ ≤ S := by
  obtain ⟨g,L,Qg,cancel⟩ := Str.exists_inv Q ori
  obtain ⟨S,_,big⟩ := Str.large_two L
  refine ⟨max S 1, le_max_right _ _, ?_⟩
  intro F G x u v hx hF hG fx gx conj hv
  have ox := Q.isOpen.mem_nhds hx
  have stay : ∀ᶠ z in 𝓝 x, F z ∈ N :=
    hF.continuousAt.eventually (Q.isOpen.mem_nhds (show F x ∈ N by rwa [fx]))
  have hlim : Tendsto h (𝓝[≠] x) (𝓝[≠] (h x)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(Q.cont.continuousAt ox).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ox] with z hz hzN
    exact fun e => hz (Q.inj hzN hx e)
  have rd : Tendsto (fun w => dist w (h x)) (𝓝[≠] (h x)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using dist_pos.2 hw⟩
    have lim := ((continuous_id.dist (continuous_const (y := h x))).tendsto (h x)).mono_left
      (nhdsWithin_le_nhds (s := {h x}ᶜ))
    simpa using lim
  have useG := hlim.eventually
    ((hasDerivAt_iff_tendsto_slope.1 hG).norm.eventually_lt_const hv)
  have useR := hlim.eventually (rd.eventually (big _ _ Qg _ (mem_image_of_mem h hx)))
  refine le_trans (b := S) ?_ (le_max_left _ _)
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hF).norm ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ox,
    nhdsWithin_le_nhds stay, nhdsWithin_le_nhds conj, useG, useR]
    with z hz hzN hzF he hs hr
  have hzx : h z ≠ h x := fun e => hz (Q.inj hzN hx e)
  have cmp : dist (h (F z)) (h x) ≤ 2 * dist (h z) (h x) := by
    rw [he, dist_eq_norm, dist_eq_norm]
    rw [slope_def_field, gx, norm_div] at hs
    exact ((div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hzx))).1 hs).le
  have res := hr (h (F z)) (h z) cmp rfl
  rw [cancel _ hzF, cancel _ hx, cancel _ hzN, dist_eq_norm, dist_eq_norm] at res
  rw [slope_def_field, fx, norm_div]
  exact (div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hz))).2 res

end MandelbrotArea.Kurik
