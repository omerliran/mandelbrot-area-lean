module

public import KB.BackCollision
public import KB.PhaseAddressBounds

/-!
# Secant estimates used on moving disks

Allow either order of the marks and include the degenerate pair. Thus
a bound for a full level applies unchanged to partial forward blocks.
-/

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

variable {c u : ℂ} {N i j : ℕ} {r : ℝ}

theorem pairScale.change (h : pairScale c N r) (hinj : Injective (x c))
    (hi : i ≤ N) (hj : j ≤ N) (hu : u ∈ closedBall c r) :
    ‖(x u i - x u j) - (x c i - x c j)‖ ≤ 1/4 * ‖x c i - x c j‖ := by
  have aux (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
      ‖(x u a - x u b) - (x c a - x c b)‖ ≤ 1/4 * ‖x c a - x c b‖ := by
    have hn := sub_ne_zero.mpr (hinj.ne hab.ne)
    have he := h a b hab hb u hu
    rw [div_sub_one hn, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)] at he
    exact he
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact aux i j hlt hj
  · simp
  · rw [← neg_sub (x u j), ← neg_sub (x c j), neg_sub_neg, norm_sub_rev, norm_neg]
    exact aux j i hlt hi

theorem pairScale.bounds (h : pairScale c N r) (hinj : Injective (x c))
    (hi : i ≤ N) (hj : j ≤ N) (hu : u ∈ closedBall c r) :
    3/4 * ‖x c i - x c j‖ ≤ ‖x u i - x u j‖ ∧
    ‖x u i - x u j‖ ≤ 5/4 * ‖x c i - x c j‖ := by
  have he := (abs_norm_sub_norm_le _ _).trans (h.change hinj hi hj hu)
  constructor <;> linarith [abs_le.mp he]

theorem pairScale.point (h : pairScale c N r) (hinj : Injective (x c))
    (hi : i ≤ N) (hu : u ∈ closedBall c r) :
    3/4 * ‖x c i‖ ≤ ‖x u i‖ ∧ ‖x u i‖ ≤ 5/4 * ‖x c i‖ := by
  simpa only [x_zero, sub_zero] using h.bounds hinj hi (Nat.zero_le N) hu

namespace Phases

variable (P : Phases c)

theorem period_add_le (a : ℕ) : P.p a + P.p a ≤ P.p (a+1) := by
  obtain ⟨k, hk⟩ := P.dvd a
  have ht := P.lt a
  rw [hk] at ht ⊢
  have hk' : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at ht
  simpa only [mul_two] using Nat.mul_le_mul_left (P.p a) hk'

theorem back_grid {a j : ℕ} (hj : P.p a ∣ j) :
    ‖P.back j‖ ≤ diam (P.X a 0) := by
  have hx : P.back j ∈ P.X a 0 := P.back_mem (by rwa [zero_add])
  simpa only [dist_zero_right] using dist_le_diam_of_mem (P.compact a 0).isBounded hx
    (show (0:ℂ) ∈ P.X a 0 from P.mem a 0)

theorem forward_grid {a j : ℕ} (hj : P.p a ∣ j) :
    ‖x c j‖ ≤ diam (P.X a 0) := by
  have hx : x c j ∈ P.X a 0 := by
    rw [← P.congr a j 0 hj.modEq_zero_nat]
    exact P.mem a j
  simpa only [dist_zero_right] using dist_le_diam_of_mem (P.compact a 0).isBounded hx
    (show (0:ℂ) ∈ P.X a 0 from P.mem a 0)

end Phases
end MandelbrotArea.Kurik.Rate
