module

public import KB.TrapTracks

/-! # The error at the join is small relative to the chart scale -/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases.Cluster

variable {c : ℂ} {P : Phases c} {l B : ℕ} {t : ℝ} (W : P.Cluster l B t)

theorem join_bound {u : ℂ} {d : ℝ} (ht : 1 < t) (hd : d < t-1)
    (hu : u ∈ ball W.H.v (d * W.H.r)) :
    dist u c ≤ t * W.H.r ∧
    dist (x u W.H.s) (W.T.y (W.H.k * P.p W.m) u) ≤ 2/(t-1)*d*P.rad W.a := by
  let p := W.H.k * P.p W.m
  let F := fun z => x z W.H.s - W.T.y p z
  let D := (t-1) * W.H.r
  have hp := W.H.pos
  have hg := sub_pos.mpr ht
  have hD : 0 < D := mul_pos hg hp
  have hsub {z : ℂ} (hz : z ∈ ball W.H.v D) : dist z c ≤ t * W.H.r := by
    have h := mem_ball.mp hz
    unfold D at h
    have h' := mem_sphere.mp W.H.loc
    linarith only [dist_triangle z W.H.v c, h, h']
  have hu' : u ∈ ball W.H.v D := ball_subset_ball (mul_le_mul_of_nonneg_right hd.le hp.le) hu
  have hhol : DifferentiableOn ℂ F (ball W.H.v D) :=
    (diff_x W.H.s).differentiableOn.sub
      ((W.T.hol p).mono (fun _ hz => (W.parameters (hsub hz)).2))
  have h0 : F W.H.v = 0 := sub_eq_zero.mpr W.H.join
  have hmap : MapsTo F (ball W.H.v D) (closedBall (F W.H.v) (2 * P.rad W.a)) := by
    intro z hz
    have hzc := hsub hz
    have hb := ((P.ρ_scale W.m).point P.injective W.H.hsp (W.parameters hzc).1).2.trans
      (mul_le_mul_of_nonneg_left (P.forward_grid W.near.step) (by norm_num))
    have he := W.near.last z hzc
    have hwidth := mul_le_mul_of_nonneg_right (show P.chartWidth l ≤ 1 from min_le_left _ _)
      (P.size W.a 0).le
    rw [h0, mem_closedBall, dist_zero_right]
    apply (norm_sub_le _ _).trans
    change ‖x z W.H.s‖ + ‖W.T.y (W.H.k * P.p W.m) z‖ ≤ 2 * diam (P.X W.a 0)
    linarith only [hb, he, hwidth, P.size W.a 0]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hhol hmap hu'
  rw [h0, dist_zero_right] at h
  refine ⟨hsub hu', ?_⟩
  rw [dist_eq_norm]
  refine h.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp hu).le
    (div_nonneg (mul_nonneg (by norm_num) (P.rad_pos W.a).le) hD.le)).trans_eq ?_)
  unfold D
  field_simp

end MandelbrotArea.Kurik.Rate.Phases.Cluster
