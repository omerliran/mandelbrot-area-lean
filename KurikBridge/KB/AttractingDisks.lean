module

public import KB.TrapDisk
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# A fixed proportion of attracting parameters at arbitrarily small scales

The return maps a closed disk into the concentric disk of one eighth
the radius. On the inner quarter the map is a contraction. Its fixed
point has derivative of norm at most one half. The iterate may depend
on the disk but the relative size of the disk is uniform.
-/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical NNReal

namespace MandelbrotArea.Kurik.Rate

theorem attracting_trap {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : Differentiable ℂ F)
    (h : MapsTo F (closedBall 0 r) (closedBall 0 (r/8))) :
    ∃ z : ℂ, F z = z ∧ ‖deriv F z‖ < 1 := by
  let U := closedBall (0:ℂ) (r/4)
  have hsub : U ⊆ closedBall 0 r := closedBall_subset_closedBall (by linarith)
  have hm : MapsTo F U U :=
    (h.mono_left hsub).mono_right (closedBall_subset_closedBall (by linarith))
  let K : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hK : (K : ℝ) = 1/2 := rfl
  have hl : LipschitzOnWith K F U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have he := regular_lipschitz hr hd (h.mono_left ball_subset_closedBall)
      (mem_closedBall.mp hz) (mem_closedBall.mp hw)
    rwa [show 2 * (r/8) / (r/2) = (K:ℝ) by rw [hK]; field_simp; ring] at he
  have hc : ContractingWith K (hm.restrict F U U) :=
    ⟨by exact_mod_cast (show (K:ℝ) < 1 by rw [hK]; norm_num),
      LipschitzWith.of_dist_le_mul fun a b => hl.dist_le_mul _ a.property _ b.property⟩
  have h0 : (0 : ℂ) ∈ U := mem_closedBall_self (by positivity)
  obtain ⟨z, hz, he, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc h0 (edist_ne_top _ _)
  have hz' := mem_closedBall.mp (h (hsub hz))
  rw [show F z = z from he] at hz'
  have hn : U ∈ 𝓝 z := closedBall_mem_nhds_of_mem (mem_ball.mpr (by linarith))
  exact ⟨z, he, (norm_deriv_le_of_lipschitzOn hn hl).trans_lt (by rw [hK]; norm_num)⟩

namespace Phases

variable {c : ℂ} (P : Phases c)

include P in
theorem attracting_disks :
    ∃ k : ℝ, 0 < k ∧ ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∃ (y : ℂ) (N : ℕ), 0 < N ∧
        ball y (k*r) ⊆ ball c r ∧
        ∀ u ∈ ball y (k*r), ∃ z : ℂ, (f u)^[N] z = z ∧ ‖deriv (f u)^[N] z‖ < 1 := by
  obtain ⟨l, hl⟩ := P.gap_depth
  obtain ⟨B, t, ht, hw⟩ := P.clusters l
  obtain ⟨s, d, hs, hs', hd, hd', h1, hb⟩ :=
    trap_sizes (K := P.chartCost l) (P.chartWidth_pos l) ht B
  refine ⟨d/2, half_pos hd, fun ε he => ?_⟩
  obtain ⟨W, hε⟩ := hw _ (half_pos he)
  have hp := W.H.pos
  have hperiod : 0 < W.H.k * P.p W.m + W.H.s :=
    lt_of_lt_of_le W.H.hs (Nat.le_add_left _ _)
  refine ⟨2*W.H.r, by positivity, by linarith, W.H.v, _, hperiod, ?_⟩
  rw [show d / 2 * (2 * W.H.r) = d * W.H.r by ring]
  constructor
  · intro u hu
    apply mem_ball.mpr
    have h := dist_triangle u W.H.v c
    rw [mem_sphere.mp W.H.loc] at h
    linarith only [h, mem_ball.mp hu, mul_lt_of_lt_one_left hp h1]
  · intro u hu
    exact attracting_trap (mul_pos hs (P.rad_pos W.a))
      ((show Differentiable ℂ (f u) by unfold f; fun_prop).iterate _)
      (W.trap hl ht hs' hd hd' hb hu)

end Phases
end MandelbrotArea.Kurik.Rate
