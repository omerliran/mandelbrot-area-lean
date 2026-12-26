module

public import MLC.FirstStep

/-!
# Controlling a univalent branch by one connected set

When the forward map sends a continuum into the branch disk, a single
point on the chosen inverse branch pins every point of that continuum.
The two diameters then control the scale of the inverse.
-/

@[expose] public section
noncomputable section

open Set Metric MLC

namespace MandelbrotArea.Kurik.Rate

variable {F G : ℂ → ℂ} {a : ℂ} {R : ℝ} {D E : Set ℂ}

/-- The local quarter theorem gives openness of the branch image. -/
private lemma inverse_image_open (hd : DifferentiableOn ℂ G (ball a R))
    (hi : InjOn G (ball a R)) : IsOpen (G '' ball a R) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball u hu
  have hpos := koebe.deriv_ne hs (hd.mono hsub) (hi.mono hsub)
  exact ⟨s * ‖deriv G u‖ / 4, by positivity,
    (koebe.quarter hs (hd.mono hsub) (hi.mono hsub)).trans (image_mono hsub)⟩

/-- The sheet through one point contains every point of the connected
input set. The two open sets in the proof are the branch image and the
complement of the image of the compact output set. -/
theorem inverse_pins_continuum (hd : DifferentiableOn ℂ G (ball a R))
    (hr : LeftInvOn F G (ball a R))
    (hD : IsPreconnected D) (hE : IsCompact E) (hsub : E ⊆ ball a R)
    (hmap : MapsTo F D E) (ha : a ∈ E) (hz : G a ∈ D) : LeftInvOn G F D := by
  have hopen := inverse_image_open hd hr.injOn
  have hclosed := (hE.image_of_continuousOn (hd.continuousOn.mono hsub)).isClosed
  have hcover : D ⊆ (G '' ball a R) ∪ (G '' E)ᶜ := by
    intro u _
    by_cases h : u ∈ G '' E
    · exact Or.inl (image_mono hsub h)
    · exact Or.inr h
  have hpin : D ⊆ G '' E := by
    intro u hu
    by_contra hn
    obtain ⟨w, hw, ⟨v, hv, h⟩, hout⟩ :=
      hD _ _ hopen hclosed.isOpen_compl hcover
        ⟨G a, hz, mem_image_of_mem G (hsub ha)⟩ ⟨u, hu, hn⟩
    subst w
    have hfv := hmap hw
    rw [hr hv] at hfv
    exact hout (mem_image_of_mem G hfv)
  intro w hw
  obtain ⟨v, hv, rfl⟩ := hpin hw
  rw [hr (hsub hv)]

/-- Lower growth follows by applying the quarter theorem at the exact
distance of a point from the center. -/
theorem inverse_lower_growth (hd : DifferentiableOn ℂ G (ball a R))
    (hi : InjOn G (ball a R)) {w : ℂ} (hw : w ∈ ball a R) :
    dist w a * ‖deriv G a‖ / 4 ≤ dist (G w) (G a) := by
  by_cases h : w = a
  · simp [h]
  have hpos := dist_pos.mpr h
  have hs : ball a (dist w a) ⊆ ball a R := ball_subset_ball (mem_ball.mp hw).le
  by_contra! hf
  obtain ⟨v, hv, he⟩ := koebe.quarter hpos (hd.mono hs) (hi.mono hs) (mem_ball.mpr hf)
  have : v = w := hi (hs hv) hw he
  subst v
  exact (lt_irrefl (dist w a)) (mem_ball.mp hv)

/-- Koebe distortion gives a common Lipschitz constant on the half disk. -/
theorem inverse_upper_growth (hR : 0 < R) (hd : DifferentiableOn ℂ G (ball a R))
    (hi : InjOn G (ball a R)) {w v : ℂ} (hw : w ∈ ball a (R / 2))
    (hv : v ∈ ball a (R / 2)) :
    dist (G w) (G v) ≤ 64 * ‖deriv G a‖ * dist w v := by
  have hs : ball a (R / 2) ⊆ ball a R := ball_subset_ball (by linarith)
  rw [dist_eq_norm, dist_eq_norm]
  refine (convex_ball a (R / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => hd.differentiableAt (isOpen_ball.mem_nhds (hs hu))) ?_ hv hw
  intro u hu
  have h := (koebe.dist hR hd hi (ρ := 1 / 2) (by norm_num) (w := u)
    (by rw [mem_ball_iff_norm] at hu; linarith)).1
  norm_num at h
  exact h

/-- The comparison is independent of the time of the branch and of the
shape of the continuum. The image set need only be in the half disk. -/
theorem inverse_diameters (hR : 0 < R)
    (hd : DifferentiableOn ℂ G (ball a R)) (hi : InjOn G (ball a R))
    (hD : IsCompact D) (hE : IsCompact E)
    (ha : a ∈ E) (hsub : E ⊆ ball a (R / 2)) (heq : G '' E = D) :
    diam D ≤ 64 * ‖deriv G a‖ * diam E ∧
    ‖deriv G a‖ * diam E ≤ 8 * diam D := by
  have hs : E ⊆ ball a R := hsub.trans (ball_subset_ball (by linarith))
  have hpos := koebe.deriv_ne hR hd hi
  constructor
  · rw [← heq]
    refine diam_le_of_forall_dist_le
      (mul_nonneg (by positivity) diam_nonneg) ?_
    rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩
    exact (inverse_upper_growth hR hd hi (hsub hw) (hsub hv)).trans
      (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hE.isBounded hw hv) (by positivity))
  · have hmap : MapsTo G E D := fun _ hw => heq ▸ mem_image_of_mem G hw
    have bound (w : ℂ) (hw : w ∈ E) : dist w a ≤ 4 * diam D / ‖deriv G a‖ := by
      rw [le_div_iff₀ hpos]
      have ht := (inverse_lower_growth hd hi (hs hw)).trans
        (dist_le_diam_of_mem hD.isBounded (hmap hw) (hmap ha))
      linarith
    rw [mul_comm, ← le_div_iff₀ hpos]
    refine diam_le_of_forall_dist_le
      (div_nonneg (mul_nonneg (by norm_num) diam_nonneg) hpos.le) ?_
    intro w hw v hv
    refine (dist_triangle_right w v a).trans ((add_le_add (bound w hw) (bound v hv)).trans ?_)
    exact le_of_eq (by ring)

end MandelbrotArea.Kurik.Rate
