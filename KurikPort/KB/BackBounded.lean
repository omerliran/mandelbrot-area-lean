module

public import KB.BackSchottky
public import KB.BackForward

/-!
# Controlling moving backward marks

First compare the backward p-th mark with the forward p-th mark.
Equality would force a critical period dividing 2p on the forward
disk. A second comparison with the backward p-th mark then controls
all surviving backward marks whose times are multiples of p.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem bounded_ratio {K θ : ℝ} (ht : θ < 1) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ {c u : ℂ} {D : ℝ} {f g : ℂ → ℂ},
      0 < D → DifferentiableOn ℂ f (ball c D) → DifferentiableOn ℂ g (ball c D) →
      (∀ z ∈ ball c D, g z ≠ 0) → (∀ z ∈ ball c D, f z ≠ 0 ∧ f z ≠ g z) →
      ‖f c‖ ≤ K * ‖g c‖ → dist u c ≤ θ * D → ‖f u‖ ≤ S * ‖g u‖ := by
  obtain ⟨S, hs, hh⟩ := bounded_omitting K ht
  refine ⟨S, hs, ?_⟩
  intro c u D f g hd hf hg hn ha hk hu
  have hb : Avoids (fun z => f z / g z) (ball c D) :=
    Or.inr (Or.inr fun z hz => ⟨div_ne_zero (ha z hz).1 (hn z hz),
      fun he => (ha z hz).2 ((div_eq_one_iff_eq (hn z hz)).mp he)⟩)
  have h0 : ‖f c / g c‖ ≤ K := by
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hn c (mem_ball_self hd)))]
  have he := hh hd (hf.div hg hn) hb h0 hu
  have hu' := mem_ball.mpr (hu.trans_lt (mul_lt_of_lt_one_left hd ht))
  rwa [Pi.div_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hn u hu'))] at he

namespace Phases

variable {c u : ℂ} (P : Phases c)

theorem grid_ratio {a : ℕ} {z w : ℂ} (hz : ‖z‖ ≤ diam (P.X a 0))
    (hw : P.δ / P.A * diam (P.X a 0) ≤ ‖w‖) :
    ‖z‖ ≤ P.A / P.δ * ‖w‖ := by
  have ha := zero_lt_one.trans_le P.one
  have hd := P.pos
  refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ P.A/P.δ)))
  rw [← mul_assoc, div_mul_div_cancel₀ hd.ne', div_self ha.ne', one_mul]

namespace BackOrbit

variable {P} {R : ℝ} (T : P.BackOrbit R)

theorem ne_forward {i j N : ℕ} {r : ℝ} (hu : u ∈ ball c (T.τ j))
    (hs : pairScale c N r) (hr : u ∈ closedBall c r) (hp : 0 < i+j) (hn : i+j ≤ N) :
    T.y j u ≠ x u i := by
  intro he
  have hh := T.iterate hu
  rw [he] at hh
  apply hs.nonreturn hp hn hr
  rw [x, Nat.add_comm, iterate_add_apply]
  exact hh

end BackOrbit

theorem moving_bound {θ : ℝ} (ht : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {R : ℝ} (T : P.BackOrbit R) {a j : ℕ} {D : ℝ} {u : ℂ},
      P.p a ∣ j → 0 < D → D ≤ T.τ j → D ≤ P.ρ (a+1) →
      dist u c ≤ θ * D → ‖T.y j u‖ ≤ C * diam (P.X a 0) := by
  obtain ⟨S, hS, hh⟩ := bounded_ratio (K := P.A / P.δ) ht
  have hs := zero_lt_one.trans_le hS
  refine ⟨S * (S * (5/4)), one_le_mul_of_one_le_of_one_le hS
    (one_le_mul_of_one_le_of_one_le hS (by norm_num)), ?_⟩
  intro R T a j D u hdvd hd hj hr hu
  rcases Nat.eq_zero_or_pos j with rfl | hjp
  · rw [T.y_zero, norm_zero]
    exact mul_nonneg (by positivity) diam_nonneg
  have hp := P.positive_period a
  have hpj := Nat.le_of_dvd hjp hdvd
  have hb := ball_subset_ball (hj.trans (T.decreasing hpj)) (x := c)
  have hf : ball c D ⊆ closedBall c (P.ρ (a+1)) := (ball_subset_ball hr).trans ball_subset_closedBall
  have h₁ := hh hd ((T.hol (P.p a)).mono hb) (diff_x (P.p a)).differentiableOn
    (fun _ hz => (P.ρ_scale (a+1)).nonreturn hp (P.lt a).le (hf hz))
    (fun _ hz => ⟨T.nz hp (hb hz), T.ne_forward (hb hz) (P.ρ_scale (a+1))
      (hf hz) (by omega) (P.period_add_le a)⟩)
    (by rw [T.y_base]; exact P.grid_ratio (P.back_period_bounds a).2 (P.x_period_bounds a).1) hu
  have h₂ : ‖T.y j u‖ ≤ S * ‖T.y (P.p a) u‖ := by
    rcases hpj.eq_or_lt with h | h
    · rw [h]
      exact le_mul_of_one_le_left (norm_nonneg _) hS
    exact hh hd ((T.hol j).mono (ball_subset_ball hj)) ((T.hol (P.p a)).mono hb)
      (fun _ hz => T.nz hp (hb hz)) (fun _ hz => ⟨T.nz hjp (ball_subset_ball hj hz),
        (T.separate h (ball_subset_ball hj hz)).symm⟩)
      (by rw [T.y_base, T.y_base]; exact P.grid_ratio (P.back_grid hdvd) (P.back_period_bounds a).1) hu
  have hu' := hf (mem_ball.mpr (hu.trans_lt (mul_lt_of_lt_one_left hd ht)))
  have h₃ := ((P.ρ_scale (a+1)).point P.injective (P.lt a).le hu').2.trans
    (mul_le_mul_of_nonneg_left (P.x_period_bounds a).2 (by norm_num))
  rw [mul_assoc S, mul_assoc S]
  exact h₂.trans (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left h₃ hs.le)) hs.le)

end Phases
end MandelbrotArea.Kurik.Rate
