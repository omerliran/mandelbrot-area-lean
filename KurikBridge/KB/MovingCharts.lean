module

public import KB.MovingSquare

/-!
# Forward chart estimates for the moving quadratic

All constants are fixed by the phase geometry. Every chart applies
on the closed parameter disk up to the selected finite horizon.
The partial-block estimate also allows zero steps.
-/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c u z w : ℂ} (P : Phases c) {a d i j l : ℕ} {ε : ℝ}

theorem near_mark_self (u : ℂ) (a l j : ℕ) : P.NearMark u a l j (x u j) := by
  unfold NearMark
  rw [dist_self]
  exact (mul_pos (P.chartWidth_pos l) (P.rad_pos a)).le

theorem chart_lipschitz (hg : P.GapDepth l) (hdepth : a+l+1 ≤ d)
    (hj : P.p a ∣ j) (hjd : j + P.p a ≤ P.p d) (hi : 1 ≤ i) (hi' : i ≤ P.p a)
    (hu : u ∈ closedBall c (P.ρ d)) (hz : P.NearMark u a l j z)
    (hw : P.NearMark u a l j w) (he : 0 ≤ ε) (hs : dist z w ≤ ε * P.rad a) :
    dist ((f u)^[i] z) ((f u)^[i] w) ≤ P.chartCost l * ε * diam (P.X a i) :=
  P.tail_cost hg hdepth hj hjd hi hi' hu hz hw he (square_control (P.rad_pos a)
    (P.near_data hj (by omega) hu hz).1 (P.near_data hj (by omega) hu hw).1 hs)

theorem from_mark (hg : P.GapDepth l) (hdepth : a+l+1 ≤ d)
    (hj : P.p a ∣ j) (hjd : j + P.p a ≤ P.p d) (hi : i ≤ P.p a)
    (hu : u ∈ closedBall c (P.ρ d)) (he : 0 ≤ ε) (he' : ε ≤ P.chartWidth l)
    (hs : dist z (x u j) ≤ ε * P.rad a) :
    dist ((f u)^[i] z) (x u (j+i)) ≤ P.chartCost l * ε * diam (P.X a i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · exact hs.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left he (P.chartCost_one l)) (P.rad_pos a).le)
  have hz : P.NearMark u a l j z := hs.trans (mul_le_mul_of_nonneg_right he' (P.rad_pos a).le)
  rw [show x u (j+i) = (f u)^[i] (x u j) by rw [x, x, Nat.add_comm, iterate_add_apply]]
  exact P.chart_lipschitz hg hdepth hj hjd hi' hi hu hz (P.near_mark_self _ _ _ _) he hs

theorem from_zero (hg : P.GapDepth l) (hdepth : a+l+1 ≤ d) (hi : 1 ≤ i)
    (hi' : i ≤ P.p a) (hu : u ∈ closedBall c (P.ρ d))
    (he : ε ≤ P.chartWidth l) (hs : ‖z‖ ≤ ε * P.rad a) :
    dist ((f u)^[i] z) (x u i) ≤ P.chartCost l * ε^2 * diam (P.X a i) := by
  have hz : P.NearMark u a l 0 z := by
    rw [NearMark, x_zero, dist_zero_right]
    exact hs.trans (mul_le_mul_of_nonneg_right he (P.rad_pos a).le)
  have ha := (strictMono_nat_of_lt_succ P.lt).monotone (show a ≤ d by omega)
  exact P.tail_cost hg hdepth (dvd_zero _) (by omega) hi hi' hu hz
    (P.near_mark_self u a l 0) (sq_nonneg _) (critical_control hs)

end MandelbrotArea.Kurik.Rate.Phases
