module

public import KB.BackBounded

/-!
# Small differences on the moving grid

A difference is either identically zero or zero-free on the parameter
disk. The same smallness threshold works for two backward marks and for
a backward mark compared with a forward mark in the shorter horizon.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

theorem moving_small {θ ε : ℝ} (ht : 0 ≤ θ) (ht' : θ < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R : ℝ} (T : P.BackOrbit R) {a N : ℕ} {D : ℝ} {u : ℂ},
      0 < D → D ≤ T.τ N → D ≤ P.ρ (a+1) → dist u c ≤ θ * D →
      ∀ j ≤ N, P.p a ∣ j →
      (∀ k ≤ N, P.p a ∣ k →
        ‖P.back j - P.back k‖ ≤ δ * diam (P.X a 0) →
        ‖T.y j u - T.y k u‖ ≤ ε * diam (P.X a 0)) ∧
      (∀ l, D ≤ P.ρ l → ∀ i, P.p a ∣ i → 0 < i+j → i+j ≤ P.p l →
        ‖P.back j - x c i‖ ≤ δ * diam (P.X a 0) →
        ‖T.y j u - x u i‖ ≤ ε * diam (P.X a 0)) := by
  let t := (θ+1)/2
  have hp : 0 < t := by unfold t; positivity
  have htl : θ < t := by unfold t; linarith
  have htr : t < 1 := by unfold t; linarith
  obtain ⟨C, hc, h⟩ := P.moving_bound htr
  have hc' := zero_lt_one.trans_le hc
  obtain ⟨δ, hd', hs⟩ := small_nonzero (show 0 ≤ 2*C + 2 by positivity)
    ((div_lt_one hp).mpr htl) he
  refine ⟨δ, hd', ?_⟩
  intro R T a N D u hd hN hr hu j hj hj'
  have hd₀ := mul_pos hp hd
  have hle : t*D ≤ D := (mul_lt_of_lt_one_left hd htr).le
  have hsub : ball c (t*D) ⊆ ball c (T.τ N) := ball_subset_ball (hle.trans hN)
  have hmem : dist u c ≤ θ / t * (t * D) := by
    rwa [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  have hbound (k : ℕ) (hk : k ≤ N) (hk' : P.p a ∣ k) (z : ℂ) (hz : z ∈ ball c (t*D)) :
      ‖T.y k z‖ ≤ C * diam (P.X a 0) :=
    h T hk' hd (hN.trans (T.decreasing hk)) hr (mem_ball.mp hz).le
  have hhol (k : ℕ) (hk : k ≤ N) : DifferentiableOn ℂ (T.y k) (ball c (t*D)) :=
    (T.hol k).mono (hsub.trans (ball_subset_ball (T.decreasing hk)))
  have hsize := P.size a 0
  constructor
  · intro k hk hk' h0
    refine hs (f := fun z => T.y j z - T.y k z) hd₀ hsize ((hhol j hj).sub (hhol k hk))
      ?_ ?_ (by simpa only [BackOrbit.y_base] using h0) hmem
    · by_cases heq : j = k
      · exact Or.inl (fun z _ => by rw [heq, sub_self])
      · exact Or.inr (fun z hz => sub_ne_zero.mpr (T.distinct hj hk heq (hsub hz)))
    · intro z hz
      refine (norm_sub_le _ _).trans ?_
      linarith only [hbound j hj hj' z hz, hbound k hk hk' z hz, hsize]
  · intro l hl i hi hip hil h0
    have hcl : ball c (t*D) ⊆ closedBall c (P.ρ l) :=
      (ball_subset_ball (hle.trans hl)).trans ball_subset_closedBall
    refine hs (f := fun z => T.y j z - x z i) hd₀ hsize
      ((hhol j hj).sub (diff_x i).differentiableOn) (Or.inr ?_) ?_
      (by simpa only [BackOrbit.y_base] using h0) hmem
    · intro z hz
      exact sub_ne_zero.mpr (T.ne_forward (T.down hj (hsub hz)) (P.ρ_scale l)
        (hcl hz) hip hil)
    · intro z hz
      have hx := ((P.ρ_scale l).point P.injective (show i ≤ P.p l by omega) (hcl hz)).2.trans
        (mul_le_mul_of_nonneg_left (P.forward_grid hi) (by norm_num))
      refine (norm_sub_le _ _).trans ?_
      linarith only [hx, hbound j hj hj' z hz, hsize, mul_pos hc' hsize]

end MandelbrotArea.Kurik.Rate.Phases
