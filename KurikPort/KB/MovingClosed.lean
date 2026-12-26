module

public import KB.MovingInverse

/-!
# Closed parameter disks and a regular tail Lipschitz estimate

The moving input is translated before taking the closure, so the
strict displacement condition on the input is preserved. Schwarz
on a recentered disk gives a bound for any two points of the
inner quarter. Both estimates include the outer parameter circle.
-/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem regular_lipschitz {F : ℂ → ℂ} {a b z w : ℂ} {R S : ℝ} (hR : 0 < R)
    (hd : Differentiable ℂ F) (hf : MapsTo F (ball a R) (closedBall b S))
    (hz : dist z a ≤ R / 4) (hw : dist w a ≤ R / 4) :
    dist (F z) (F w) ≤ (2*S)/(R/2) * dist z w := by
  have hwa : w ∈ ball a R := mem_ball.mpr (by linarith)
  have hm : MapsTo F (ball w (R/2)) (closedBall (F w) (2*S)) := by
    intro y hy
    have hya : y ∈ ball a R := mem_ball.mpr ((dist_triangle y w a).trans_lt
      (by linarith [mem_ball.mp hy]))
    exact mem_closedBall.mpr ((dist_triangle_right _ _ b).trans
      (by linarith only [mem_closedBall.mp (hf hya), mem_closedBall.mp (hf hwa)]))
  have hz' : z ∈ closedBall w (R/2) := mem_closedBall.mpr
    ((dist_triangle_right _ _ a).trans (by linarith only [hz, hw]))
  have hc : IsClosed {y | dist (F y) (F w) ≤ 2*S/(R/2)*dist y w} :=
    isClosed_le (hd.continuous.dist continuous_const)
      (continuous_const.mul (continuous_id.dist continuous_const))
  have hs : ball w (R/2) ⊆ {y | dist (F y) (F w) ≤ 2*S/(R/2)*dist y w} :=
    fun _ hy => Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hm hy
  have hh := closure_minimal hs hc
  rw [closure_ball w (half_pos hR).ne'] at hh
  exact hh hz'

namespace Phases

variable {c u : ℂ} (P : Phases c) {a d i j l : ℕ}

def tailRadius (l : ℕ) := P.inputFactor l * (P.δ / P.A)^2

theorem tailRadius_pos (l : ℕ) : 0 < P.tailRadius l :=
  mul_pos (P.inputFactor_pos l) (pow_pos (div_pos P.pos (zero_lt_one.trans_le P.one)) _)

theorem regular_closed (hg : P.GapDepth l) (hdepth : a+l+1 ≤ d)
    (hj : P.p a ∣ j) (hjd : j + P.p a ≤ P.p d) (hi : 1 ≤ i) (hi' : i ≤ P.p a)
    (hu : u ∈ closedBall c (P.ρ d)) :
    MapsTo (f u)^[i-1] (ball (x u (j+1)) (P.tailRadius l * P.rad a ^ 2))
      (closedBall (x u (j+i)) (P.outputDisk a i)) := by
  intro z hz
  let w := z - x u (j+1)
  have hw : ‖w‖ < P.inputFactor l * diam (P.X a 1) := by
    have hh := mem_ball_iff_norm.mp hz
    rw [tailRadius, mul_assoc, rad, ← mul_pow] at hh
    exact hh.trans_le (mul_le_mul_of_nonneg_left (P.phase_one_bounds a).1 (P.inputFactor_pos l).le)
  let Y := fun v => (f v)^[i-1] (x v (j+1) + w)
  let V := {v | dist (Y v) (x v (j+i)) ≤ P.outputDisk a i}
  have hY : Continuous Y := by
    have h := Transport.hol_iter (S := (univ : Set ℂ)) differentiableOn_id
      (((diff_x (j+1)).differentiableOn).add_const w) (i-1)
    exact continuousOn_univ.mp h.continuousOn
  have hc : IsClosed V := isClosed_le (hY.dist (diff_x (j+i)).continuous) continuous_const
  have hb : ball c (P.ρ d) ⊆ V := by
    intro v hv
    have hm := P.regular_window hg hdepth hj hjd hi hi' hv
    have hin : x v (j+1) + w ∈ ball (x v (j+1)) (P.inputFactor l * diam (P.X a 1)) := by
      rwa [mem_ball_iff_norm, add_sub_cancel_left]
    exact (mem_ball.mp (hm hin)).le
  have hh := closure_minimal hb hc
  rw [closure_ball c (P.ρ_pos d).ne'] at hh
  have h := hh hu
  change dist ((f u)^[i-1] (x u (j+1) + (z - x u (j+1)))) (x u (j+i)) ≤ P.outputDisk a i at h
  rw [add_sub_cancel] at h
  exact mem_closedBall.mpr h

end Phases
end MandelbrotArea.Kurik.Rate
