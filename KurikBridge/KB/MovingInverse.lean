module

public import KB.MovingDisk
public import KB.MovingPair
public import KB.PhaseInverseGeometry

/-! # A single inverse branch through the moving marks -/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c u : ℂ} (P : Phases c) {a d i j k l : ℕ}

theorem mark_tail (z : ℂ) (s : ℕ) (hi : 1 ≤ i) :
    (f z)^[i-1] (x z (s+1)) = x z (s+i) := by
  rw [x, x, ← iterate_add_apply, show i-1+(s+1) = s+i by omega]

theorem moving_inverse (hg : P.GapDepth l) (hj : P.p a ∣ j)
    (hn : k = j + P.p (a+l) ∨ j = k + P.p (a+l)) (hi : 1 ≤ i) (hi' : i ≤ P.p a)
    (hjd : j + P.p a ≤ P.p d) (hkd : k + P.p a ≤ P.p d)
    (hu : u ∈ ball c (P.ρ d)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x u (j+i)) (P.outputDisk a i)) ∧
      LeftInvOn (f u)^[i-1] G (ball (x u (j+i)) (P.outputDisk a i)) ∧
      G (x u (j+i)) = x u (j+1) ∧ G (x u (k+i)) = x u (k+1) := by
  let Z := P.X (a+l) (j+1)
  have hmap : MapsTo (f c)^[i-1] Z (ball (x c (j+i)) (P.outputDisk a i)) := by
    intro z hz
    have h := P.inv_phase_map (show z ∈ P.X (a+l) (j+1) from hz) (i-1)
    rw [show j+1+(i-1)=j+i by omega] at h
    have hD := hg a (j+i)
    rw [P.grid_congr hj] at hD
    apply mem_ball.mpr
    refine (dist_le_diam_of_mem (P.compact _ _).isBounded h (P.mem _ _)).trans_lt ?_
    unfold outputDisk
    linarith only [hD, mul_pos P.pos (P.size a i)]
  have hclose (v : ℂ) (hv : v ∈ ball c (P.ρ d)) :
      x v (k+i) ∈ ball (x v (j+i)) (P.outputDisk a i) :=
    mem_ball.mpr ((P.neighbor_bounds hg hj hn hi' hjd hkd (ball_subset_closedBall hv)).2.trans
      (half_lt_self (P.outputDisk_pos _ _)))
  exact moving_pair_lift (n := i-1) isOpen_ball (convex_ball c _) (mem_ball_self (P.ρ_pos d))
    (P.outputDisk_pos a i) (diff_x (j+i)).continuous.continuousOn
    (diff_x (k+i)).continuous.continuousOn (diff_x (j+1)).continuous.continuousOn
    (diff_x (k+1)).continuous.continuousOn (fun v _ => mark_tail v j hi)
    (fun v _ => mark_tail v k hi)
    (fun _ hv t ht ht' => P.output_avoids hj hi' hjd (ball_subset_closedBall hv) t ht (by omega))
    hclose (P.conn _ _).isPreconnected (P.mem _ _) (P.neighbor_mem hn 1) hmap u hu

def inputFactor (l : ℕ) := 3/4 * (P.δ / P.A^(l+1)) / (64 * 4)

theorem inputFactor_pos (l : ℕ) : 0 < P.inputFactor l := by
  have := P.pos
  have := zero_lt_one.trans_le P.one
  unfold inputFactor
  positivity

theorem regular_window (hg : P.GapDepth l) (hdepth : a+l+1 ≤ d)
    (hj : P.p a ∣ j) (hjd : j + P.p a ≤ P.p d) (hi : 1 ≤ i) (hi' : i ≤ P.p a)
    (hu : u ∈ ball c (P.ρ d)) :
    MapsTo (f u)^[i-1] (ball (x u (j+1)) (P.inputFactor l * diam (P.X a 1)))
      (ball (x u (j+i)) (P.outputDisk a i)) := by
  obtain ⟨k, hkd, hn⟩ := P.grid_neighbor (Nat.le_add_right _ _) hdepth hj hjd
  obtain ⟨G, hd, hr, h₁, h₂⟩ := P.moving_inverse hg hj hn hi hi' hjd hkd hu
  have hp := P.outputDisk_pos a i
  have hl := (P.neighbor_bounds hg hj hn (P.positive_period a) hjd hkd
    (ball_subset_closedBall hu)).1
  have hb := (P.neighbor_bounds hg hj hn hi' hjd hkd (ball_subset_closedBall hu)).2
  have he := inverse_upper_growth hp hd hr.injOn (mem_ball.mpr hb) (mem_ball_self (half_pos hp))
  rw [h₂, h₁] at he
  have hs := he.trans (mul_le_mul_of_nonneg_left (hb.trans (half_lt_self hp)).le (by positivity))
  have hq := koebe.quarter hp hd hr.injOn
  rw [h₁] at hq
  have hsub : ball (x u (j+1)) (P.inputFactor l * diam (P.X a 1)) ⊆
      G '' ball (x u (j+i)) (P.outputDisk a i) := by
    refine (ball_subset_ball ?_).trans hq
    unfold inputFactor
    linarith only [hl, hs]
  intro z hz
  obtain ⟨v, hv, rfl⟩ := hsub hz
  rw [hr hv]
  exact hv

end MandelbrotArea.Kurik.Rate.Phases
