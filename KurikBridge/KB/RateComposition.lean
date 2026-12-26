module

public import KB.RateReflected

/-!
# Compactness of a composition at a moving regular preimage

The first input tends to an interior point of the outer chart. Uniform
bounds for the inner derivative give one common disk. On it a subsequence
of the compositions has a univalent limit with the required value.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

variable {R A D : ℝ} {G U : ℕ → ℂ → ℂ} {V : ℂ → ℂ} {w : ℂ}

theorem small_chart_disk (hR : 0 < R) (hD : 0 < D)
    (hd : ∀ i, DifferentiableOn ℂ (G i) (ball 0 R))
    (hi : ∀ i, InjOn (G i) (ball 0 R)) (hhi : ∀ i, ‖deriv (G i) 0‖ ≤ D)
    (hw : w ∈ ball (0 : ℂ) (R/4)) (ht : Tendsto (fun i => G i 0) atTop (𝓝 w)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ᶠ i in atTop, MapsTo (G i) (ball (0 : ℂ) r) (ball 0 R) := by
  let r := min (R/2) (R/2/(64*D))
  refine ⟨r, lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans (by linarith), ?_⟩
  filter_upwards [ht.eventually (isOpen_ball.mem_nhds hw)] with i h0
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) (R/2) := ball_subset_ball (min_le_left _ _) hz
  have hs : dist z 0 ≤ R/2/(64*D) := (mem_ball.mp hz).le.trans (min_le_right _ _)
  have hu := inverse_upper_growth hR (hd i) (hi i) hz' (mem_ball_self (by positivity))
  have hb : 64 * D * dist z 0 ≤ R/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hs
  have hh := hu.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hhi i) (by norm_num)) dist_nonneg).trans hb)
  exact mem_ball.mpr ((dist_triangle _ (G i 0) _).trans_lt (by linarith [mem_ball.mp h0]))

theorem composition_limit (hR : 0 < R) (hA : 0 < A) (hD : 0 < D)
    (hd : ∀ i, DifferentiableOn ℂ (G i) (ball 0 R))
    (hi : ∀ i, InjOn (G i) (ball 0 R))
    (hlo : ∀ i, A ≤ ‖deriv (G i) 0‖) (hhi : ∀ i, ‖deriv (G i) 0‖ ≤ D)
    (hw : w ∈ ball (0 : ℂ) (R/4)) (ht : Tendsto (fun i => G i 0) atTop (𝓝 w))
    (hud : ∀ i, DifferentiableOn ℂ (U i) (ball 0 R))
    (hui : ∀ i, InjOn (U i) (ball 0 R))
    (he : TendstoLocallyUniformlyOn U V atTop (ball 0 (R/4)))
    (hv : DifferentiableOn ℂ V (ball 0 (R/4))) (hvi : InjOn V (ball 0 (R/4))) :
    ∃ (r : ℝ) (φ : ℕ → ℕ) (W : ℂ → ℂ), 0 < r ∧ r ≤ R ∧ StrictMono φ ∧
      (∀ i, MapsTo (G (φ i)) (ball 0 r) (ball 0 R)) ∧
      W 0 = V w ∧ DifferentiableOn ℂ W (ball 0 r) ∧ InjOn W (ball 0 r) ∧
      TendstoLocallyUniformlyOn (fun i => U (φ i) ∘ G (φ i)) W atTop (ball 0 r) := by
  have ht' : Tendsto (fun i => G i 0) atTop (𝓝[ball 0 (R/4)] w) := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hw)]
  have hz := he.tendsto_comp (hv.continuousOn w hw) hw ht'
  have hs : ball (0 : ℂ) (R/4) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hp := (he.deriv (Eventually.of_forall (fun i => (hud i).mono hs)) isOpen_ball)
    |>.tendsto_comp ((hv.deriv isOpen_ball).continuousOn w hw) hw ht'
  obtain ⟨δ, hδ, hsub⟩ := isOpen_iff.mp isOpen_ball w hw
  have hvp := MLC.koebe.deriv_ne hδ (hv.mono hsub) (hvi.mono hsub)
  let L := ‖deriv V w‖ / 2
  let H := ‖deriv V w‖ + 1
  have hL : 0 < L := half_pos hvp
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨r, hr, hrR, hm⟩ := small_chart_disk hR hD hd hi hhi hw ht
  let F := fun i => U i ∘ G i
  have good : ∀ᶠ i in atTop, MapsTo (G i) (ball 0 r) (ball 0 R) ∧
      ‖F i 0‖ ≤ ‖V w‖ + 1 ∧ L*A ≤ ‖deriv (F i) 0‖ ∧ ‖deriv (F i) 0‖ ≤ H*D := by
    filter_upwards [hm, hz.norm.eventually (gt_mem_nhds (lt_add_one ‖V w‖)),
      hp.norm.eventually (lt_mem_nhds (half_lt_self hvp)),
      hp.norm.eventually (gt_mem_nhds (lt_add_one ‖deriv V w‖))] with i hmi hz' h1 h2
    have hG := (hd i).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
    have hU := (hud i).differentiableAt (isOpen_ball.mem_nhds (hmi (mem_ball_self hr)))
    refine ⟨hmi, le_of_lt hz', ?_⟩
    rw [show deriv (F i) 0 = _ from (hU.hasDerivAt.comp 0 hG.hasDerivAt).deriv, norm_mul]
    exact ⟨mul_le_mul (le_of_lt h1) (hlo i) hA.le (norm_nonneg _),
      mul_le_mul (le_of_lt h2) (hhi i) (norm_nonneg _) hH.le⟩
  obtain ⟨m, hm'⟩ := eventually_atTop.1 good
  let g := fun i : ℕ => m+i
  have hg : StrictMono g := fun _ _ h => Nat.add_lt_add_left h _
  have hg' (i : ℕ) := hm' (g i) (Nat.le_add_right m i)
  have sub := ball_subset_ball (x := (0:ℂ)) hrR
  obtain ⟨φ, W, hφ, hdW, hiW, htW⟩ := inverse_chart_limit
    (U := F ∘ g) (a := 0) hr (mul_pos hL hA)
    (fun i => (hud _).comp ((hd _).mono sub) (hg' i).1)
    (fun i => (hui _).comp ((hi _).mono sub) (hg' i).1)
    (fun i => (hg' i).2.1) (fun i => (hg' i).2.2.1) (fun i => (hg' i).2.2.2)
  have h4 : 0 < r / 4 := by positivity
  have h4' : r / 4 ≤ r := by linarith
  refine ⟨r/4, g ∘ φ, W, h4, h4'.trans hrR, hg.comp hφ,
    fun i z hz' => (hg' (φ i)).1 (ball_subset_ball h4' hz'), ?_, hdW, hiW, htW⟩
  exact tendsto_nhds_unique (htW.tendsto_at (mem_ball_self h4))
    (hz.comp (hg.comp hφ).tendsto_atTop)

end MandelbrotArea.Kurik.Rate
