module

public import KB.BackSchottky
public import KB.SecantDepth

/-!
# A quotient of two moving secants

Subtract the two normalized coordinates based at the same pair.
Their common bound is independent of the distance of the tested
points from one another.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

def PointBound (K S : ℝ) : Prop :=
  ∀ {c u : ℂ} {D : ℝ} {g : ℂ → ℂ}, 0 < D → DifferentiableOn ℂ g (ball c D) →
    Avoids g (ball c D) → ‖g c‖ ≤ K → dist u c ≤ 1/2 * D → ‖g u‖ ≤ S

theorem point_bound (K : ℝ) : ∃ S : ℝ, 1 ≤ S ∧ PointBound K S :=
  bounded_omitting K (by norm_num : (1:ℝ)/2 < 1)

variable {c : ℂ} {D : ℝ} {N : ℕ} {Y : ℕ → ℂ → ℂ}

structure Motion (Y : ℕ → ℂ → ℂ) (N : ℕ) (c : ℂ) (D : ℝ) : Prop where
  pos : 0 < D
  hol : ∀ i ≤ N, DifferentiableOn ℂ (Y i) (ball c D)
  sep : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → ∀ u ∈ ball c D, Y i u ≠ Y j u

namespace Motion

variable (M : Motion Y N c D) {i j k l : ℕ} {u : ℂ} {K S : ℝ}

include M in
theorem coordinate (hb : PointBound K S) (hi : i ≤ N) (hkl : k < l) (hl : l ≤ N)
    (h0 : dist (Y i c) (Y k c) ≤ K * dist (Y k c) (Y l c))
    (hu : dist u c ≤ 1/2 * D) : ‖(Y i u - Y k u) / (Y k u - Y l u)‖ ≤ S := by
  let g := fun z => (Y i z - Y k z) / (Y l z - Y k z)
  have hk := hkl.le.trans hl
  have hne (z : ℂ) (hz : z ∈ ball c D) : Y l z - Y k z ≠ 0 :=
    sub_ne_zero.mpr (M.sep _ hl _ hk hkl.ne' z hz)
  have hd : DifferentiableOn ℂ g (ball c D) :=
    ((M.hol i hi).sub (M.hol k hk)).div ((M.hol l hl).sub (M.hol k hk)) hne
  have ha : Avoids g (ball c D) := by
    by_cases h : i = k
    · exact Or.inl (fun z _ => by simp only [g, h, sub_self, zero_div])
    by_cases h' : i = l
    · exact Or.inr (Or.inl (fun z hz => by simpa only [g, h'] using div_self (hne z hz)))
    refine Or.inr (Or.inr (fun z hz => ⟨div_ne_zero (sub_ne_zero.mpr (M.sep _ hi _ hk h z hz))
      (hne z hz), fun he => ?_⟩))
    exact M.sep _ hi _ hl h' z hz (sub_left_inj.mp ((div_eq_one_iff_eq (hne z hz)).mp he))
  have hgn : ‖g c‖ ≤ K := by
    unfold g
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hne c (mem_ball_self M.pos))),
      ← dist_eq_norm, ← dist_eq_norm, dist_comm (Y l c)]
    exact h0
  have h := hb M.pos hd ha hgn hu
  unfold g at h
  rwa [norm_div, norm_sub_rev (Y l u), ← norm_div] at h

include M in
theorem variation {α T : ℝ} (hb : PointBound K S) (hi : i < j) (hj : j ≤ N)
    (hk : k < l) (hl : l ≤ N)
    (h0 : dist (Y i c) (Y k c) ≤ K * dist (Y k c) (Y l c))
    (h1 : dist (Y j c) (Y k c) ≤ K * dist (Y k c) (Y l c))
    (ha : 0 < α) (ha' : α * dist (Y k c) (Y l c) ≤ dist (Y i c) (Y j c))
    (ht : T ≤ 1/2) (hu : dist u c ≤ T * (D/2))
    (hs : 4*T*Real.log ((2*S+1)/α) ≤ 1/32) :
    ‖((Y i u - Y j u)/(Y k u - Y l u)) / ((Y i c - Y j c)/(Y k c - Y l c)) - 1‖ ≤ 1/16 := by
  let q := fun z => (Y i z - Y j z) / (Y k z - Y l z)
  have hc := mem_ball_self (x := c) M.pos
  have hsub : ball c (D/2) ⊆ ball c D := ball_subset_ball (half_lt_self M.pos).le
  have hne (z : ℂ) (hz : z ∈ ball c D) : Y k z - Y l z ≠ 0 :=
    sub_ne_zero.mpr (M.sep _ (hk.le.trans hl) _ hl hk.ne z hz)
  have hd : DifferentiableOn ℂ q (ball c D) :=
    ((M.hol i (hi.le.trans hj)).sub (M.hol j hj)).div
      ((M.hol k (hk.le.trans hl)).sub (M.hol l hl)) hne
  refine slow_variation (half_pos M.pos) ht hu ha (hd.mono hsub)
    (fun z hz => div_ne_zero (sub_ne_zero.mpr
      (M.sep _ (hi.le.trans hj) _ hj hi.ne z (hsub hz))) (hne z (hsub hz))) ?_ ?_ hs
  · intro z hz
    have hm : dist z c ≤ 1/2 * D := by linarith only [mem_ball.mp hz]
    have h₁ := M.coordinate hb (hi.le.trans hj) hk hl h0 hm
    have h₂ := M.coordinate hb hj hk hl h1 hm
    have h := norm_sub_le ((Y i z-Y k z)/(Y k z-Y l z)) ((Y j z-Y k z)/(Y k z-Y l z))
    rw [← sub_div, sub_sub_sub_cancel_right] at h
    unfold q
    linarith only [h, h₁, h₂]
  · unfold q
    rwa [norm_div, le_div_iff₀ (norm_pos_iff.mpr (hne c hc)), ← dist_eq_norm, ← dist_eq_norm]

end Motion
end MandelbrotArea.Kurik.Rate
