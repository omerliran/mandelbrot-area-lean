module

public import KB.MovingClosed

/-!
# Uniform control of the first squaring

The critical step is estimated separately. It contributes a single
Lipschitz factor for two nearby inputs and a squared displacement
when the reference input is the critical point.
-/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem square_control {u z w : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hz : ‖z‖ ≤ 5/2 * r) (hw : ‖w‖ ≤ 5/2 * r) (he : dist z w ≤ ε * r) :
    dist (f u z) (f u w) ≤ 5 * ε * r^2 := by
  rw [dist_eq_norm, f, f, add_sub_add_right_eq_sub, sq_sub_sq, norm_mul]
  have hs : ‖z + w‖ ≤ 5 * r := (norm_add_le _ _).trans (by linarith)
  rw [dist_eq_norm] at he
  exact (mul_le_mul hs he (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem critical_control {u z : ℂ} {r ε : ℝ} (he : ‖z‖ ≤ ε * r) :
    dist (f u z) (f u 0) ≤ 5 * ε^2 * r^2 := by
  rw [dist_eq_norm, f, f, add_sub_add_right_eq_sub, zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [mul_pow]
  nlinarith only [mul_nonneg (sq_nonneg ε) (sq_nonneg r)]

namespace Phases

variable {c u z w : ℂ} (P : Phases c) {a d i j l : ℕ} {ε : ℝ}

def chartWidth (l : ℕ) := min 1 (P.tailRadius l / 20)
def chartCost (l : ℕ) := max 1 (10 * P.δ / P.tailRadius l)

theorem chartWidth_pos (l : ℕ) : 0 < P.chartWidth l :=
  lt_min one_pos (div_pos (P.tailRadius_pos l) (by norm_num))

theorem chartCost_one (l : ℕ) : 1 ≤ P.chartCost l := le_max_left _ _

def NearMark (u : ℂ) (a l j : ℕ) (z : ℂ) :=
  dist z (x u j) ≤ P.chartWidth l * P.rad a

theorem near_data (hj : P.p a ∣ j) (hjd : j ≤ P.p d) (hu : u ∈ closedBall c (P.ρ d))
    (hz : P.NearMark u a l j z) :
    ‖z‖ ≤ 5/2 * P.rad a ∧
      dist (f u z) (x u (j+1)) ≤ P.tailRadius l * P.rad a ^ 2 / 4 := by
  have hp := P.rad_pos a
  have hb : ‖x u j‖ ≤ 5/4 * P.rad a :=
    ((P.ρ_scale d).point P.injective hjd hu).2.trans
      (mul_le_mul_of_nonneg_left (P.forward_grid hj) (by norm_num))
  have ha : ‖z‖ ≤ 5/2 * P.rad a := by
    have hv := dist_triangle z (x u j) 0
    rw [dist_zero_right, dist_zero_right] at hv
    have hl := hz.trans (mul_le_mul_of_nonneg_right
      (show P.chartWidth l ≤ 1 from min_le_left _ _) hp.le)
    linarith only [hv, hl, hb, hp]
  refine ⟨ha, ?_⟩
  have hs := square_control (u := u) hp ha (show ‖x u j‖ ≤ 5/2 * P.rad a by linarith) hz
  rw [show x u (j+1) = f u (x u j) from x_succ _ _]
  refine hs.trans ?_
  have hw := mul_le_mul_of_nonneg_right (show P.chartWidth l ≤ P.tailRadius l / 20 from
    min_le_right _ _) (sq_nonneg (P.rad a))
  linarith only [hw]

theorem tail_cost (hg : P.GapDepth l) (hdepth : a+l+1 ≤ d)
    (hj : P.p a ∣ j) (hjd : j + P.p a ≤ P.p d) (hi : 1 ≤ i) (hi' : i ≤ P.p a)
    (hu : u ∈ closedBall c (P.ρ d)) (hz : P.NearMark u a l j z)
    (hw : P.NearMark u a l j w) (he : 0 ≤ ε)
    (hs : dist (f u z) (f u w) ≤ 5*ε*P.rad a^2) :
    dist ((f u)^[i] z) ((f u)^[i] w) ≤ P.chartCost l * ε * diam (P.X a i) := by
  have hp := P.rad_pos a
  have hr := P.tailRadius_pos l
  have hd := P.pos
  have hm := P.regular_closed hg hdepth hj hjd hi hi' hu
  have ht : Differentiable ℂ (f u)^[i-1] :=
    (show Differentiable ℂ (f u) by unfold f; fun_prop).iterate _
  have h := regular_lipschitz (by positivity) ht hm (P.near_data hj (by omega) hu hz).2
    (P.near_data hj (by omega) hu hw).2
  rw [← iterate_succ_apply, ← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hi] at h
  refine (h.trans (mul_le_mul_of_nonneg_left hs
    (div_nonneg (mul_nonneg (by norm_num) (P.outputDisk_pos _ _).le) (by positivity)))).trans ?_
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 10 * P.δ / P.tailRadius l ≤ P.chartCost l from le_max_right _ _) he)
    (diam_nonneg (s := P.X a i))
  apply le_trans (le_of_eq ?_) hv
  unfold outputDisk
  field_simp
  ring

end Phases
end MandelbrotArea.Kurik.Rate
