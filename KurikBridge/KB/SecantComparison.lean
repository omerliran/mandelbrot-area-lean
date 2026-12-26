module

public import KB.SecantReference
public import KB.SecantTransfer

/-! # Comparing the two pairs on a parameter disk -/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c u : ℂ} {P : Phases c} {R D : ℝ} {m n N i j : ℕ}

namespace BackOrbit

variable (T : P.BackOrbit R)

def reverse (N v : ℕ) (u : ℂ) := T.y (N-v) u

theorem motion (hn : P.p n ≤ N) (hd : 0 < D) (ht : D ≤ T.τ N) :
    Motion (T.reverse N) (P.p n) c D := by
  refine ⟨hd, fun i _ => (T.hol _).mono (ball_subset_ball
    (ht.trans (T.decreasing (Nat.sub_le _ _)))), ?_⟩
  intro i hi j hj h u hu
  exact T.distinct (Nat.sub_le N i) (Nat.sub_le N j) (by omega) (ball_subset_ball ht hu)

theorem base_phase (hn : P.p n ≤ N) (hv : P.p (n+1) ∣ N) :
    P.InPhase n (fun i => T.reverse N i c) := by
  intro i hi
  change T.y (N-i) c ∈ P.X (n+1) i
  rw [T.y_base]
  exact P.reverse_in_phase hn hv i hi

end BackOrbit

variable {T : P.BackOrbit R}

theorem Shadows.pair {α : ℝ} (h : P.Shadows T m n N (α/128)) (ha : 0 < α)
    (hi : i ≤ P.p n) (hj : j ≤ P.p n) (hd : diam (P.X m i) ≤ D)
    (hd' : diam (P.X m j) ≤ D) (hb : α * D ≤ dist (x c i) (x c j))
    (hu : u ∈ closedBall c (P.ρ n)) :
    dist (x u i - x u j) (T.reverse N i u - T.reverse N j u) ≤ ‖x c i - x c j‖/64 := by
  rw [dist_eq_norm] at hb
  exact pair_error ((h u hu i hi).trans (mul_le_mul_of_nonneg_left hd (by positivity)))
    ((h u hu j hj).trans (mul_le_mul_of_nonneg_left hd' (by positivity))) hb

theorem short_change (P : Phases c) (hi : i < j) (hj : j ≤ P.p (m+1))
    (hu : u ∈ closedBall c (P.ρ n)) (hr : P.ρ n / P.ρ (m+1) ≤ 1/16) :
    dist (x u i - x u j) (x c i - x c j) ≤ 1/64 * ‖x c i - x c j‖ := by
  have hp := P.ρ_pos (m+1)
  have hle := (div_le_iff₀ hp).mp hr
  have hc := mem_closedBall.mp hu
  rw [← ratio_close_iff (sub_ne_zero.mpr (P.injective.ne hi.ne))]
  have hs : u ∈ closedBall c (P.ρ (m+1)) := mem_closedBall.mpr (by linarith)
  refine ((P.ρ_scale (m+1)).ratio_bound P.injective hi hj hs).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith only [hle, hc]

theorem ref_distance (P : Phases c) {x y : ℝ} (hx : x ≤ D) (hy : P.δ/P.A*D ≤ y) :
    x ≤ P.A/P.δ * y := by
  have ha := zero_lt_one.trans_le P.one
  have hd := P.pos
  refine hx.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ P.A/P.δ)))
  rw [← mul_assoc, div_mul_div_cancel₀ hd.ne', div_self ha.ne', one_mul]

end MandelbrotArea.Kurik.Rate.Phases
