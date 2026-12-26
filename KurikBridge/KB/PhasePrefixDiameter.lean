module

public import KB.PhasePrefixRatio

/-!
# Diameter estimates from comparison of triples

Fixing one anchor in a child set avoids any assumption on the shape
or local connectivity of the child.
-/

public section
noncomputable section

open Set Function Metric
open scoped Classical

namespace MandelbrotArea.Kurik.Rate.Prefix

variable {S X Y : Set ℂ} {u v : ℂ → ℂ} {C L : ℝ}

lemma diam_from_anchor {z : ℂ} {r : ℝ} (hX : X.Nonempty)
    (h : ∀ a ∈ X, ‖a - z‖ ≤ r) : diam X ≤ 2 * r := by
  rw [two_mul]
  refine diam_le_of_forall_dist_le_of_nonempty hX (fun a ha b hb => ?_)
  refine (dist_triangle a z b).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm]; exact h a ha
  · rw [dist_comm, dist_eq_norm]; exact h b hb

lemma Bound.diam_point (h : Bound S u v C L)
    (hx : X ⊆ S) (hu : Bornology.IsBounded (u '' X))
    {z b : ℂ} (hz : z ∈ X) (hb : b ∈ S)
    (hc : diam (u '' X) ≤ C * ‖u b - u z‖) :
    diam (v '' X) ≤ 2 * L * ‖v b - v z‖ := by
  rw [mul_assoc]
  refine diam_from_anchor (z := v z) ⟨_, mem_image_of_mem v hz⟩ ?_
  rintro _ ⟨a,ha,rfl⟩
  refine h a (hx ha) b hb z (hx hz) (le_trans ?_ hc)
  rw [← dist_eq_norm]
  exact dist_le_diam_of_mem hu (mem_image_of_mem u ha) (mem_image_of_mem u hz)

/-- Distortion of a parent to child diameter ratio by changing coordinates. -/
lemma Bound.diameters (h : Bound S u v (2 * C) L) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hs : IsCompact S) (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hx : X ⊆ S) (hy : Y ⊆ X) (hyc : IsCompact Y) (hy₀ : Y.Nonempty)
    (hc : diam (u '' X) ≤ C * diam (u '' Y)) :
    diam (v '' X) ≤ 2 * L * diam (v '' Y) := by
  obtain ⟨z, hz⟩ := hy₀
  have hyS := hy.trans hx
  obtain ⟨b, hb, hm⟩ := hyc.exists_isMaxOn ⟨z, hz⟩
    (f := fun w => ‖u w - u z‖) ((hu.mono hyS).sub continuousOn_const).norm
  have hrad : diam (u '' Y) ≤ 2 * ‖u b - u z‖ := by
    refine diam_from_anchor (z := u z) ⟨_, mem_image_of_mem u hz⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hm hw
  have hf : diam (u '' X) ≤ 2 * C * ‖u b - u z‖ := by
    refine hc.trans ((mul_le_mul_of_nonneg_left hrad hC).trans_eq ?_)
    ring
  have hvY := (hyc.image_of_continuousOn (hv.mono hyS)).isBounded
  have hbound := (hs.image_of_continuousOn hu).isBounded.subset (image_mono hx)
  refine (h.diam_point hx hbound (hy hz) (hyS hb) hf).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← dist_eq_norm]
  exact dist_le_diam_of_mem hvY (mem_image_of_mem v hb) (mem_image_of_mem v hz)

/-- A positive diameter downstairs forces positive diameter upstairs. -/
lemma positive_of_image (hc : IsCompact X) (hp : 0 < diam (u '' X)) : 0 < diam X := by
  apply Metric.diam_pos _ hc.isBounded
  by_contra h
  have hsub : X.Subsingleton := Set.not_nontrivial_iff.mp h
  exact hp.ne' (diam_subsingleton (hsub.image u))

/-- A bound for a pair of disjoint compacta, in the form convenient for a
finite family of first-level phases. -/
lemma compact_bound (hc : IsCompact X) (kd : IsCompact Y) (nx : X.Nonempty)
    (ny : Y.Nonempty) (hd : Disjoint X Y) (A : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ X, ∀ w ∈ Y, A ≤ C * ‖z - w‖ := by
  obtain ⟨⟨z,w⟩, ⟨hz,hw⟩, hmin⟩ := (hc.prod kd).exists_isMinOn (nx.prod ny)
    (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖) (by fun_prop)
  have hne : z ≠ w := fun e => Set.disjoint_left.1 hd hz (e.symm ▸ hw)
  have hpos := norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine ⟨A / ‖z - w‖, by positivity, fun z' hz' w' hw' => ?_⟩
  calc
    A = A / ‖z - w‖ * ‖z - w‖ := (div_mul_cancel₀ A hpos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmin (show (z',w') ∈ X ×ˢ Y from ⟨hz',hw'⟩))
      (by positivity)

end MandelbrotArea.Kurik.Rate.Prefix
