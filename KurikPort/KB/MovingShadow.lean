module

public import KB.MovingPropagation

/-!
# An extended backward orbit shadows every forward mark

Only the depth difference L and requested error enter the choice
of the extra backward depth. The comparison is uniform in all
marks through the tested period and includes the parameter circle.
-/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

def Shadows {R : ℝ} (T : P.BackOrbit R) (a n N : ℕ) (ε : ℝ) : Prop :=
  ∀ u ∈ closedBall c (P.ρ n), ∀ i ≤ P.p n,
    dist (T.y (N-i) u) (x u i) ≤ ε * diam (P.X a i)

theorem shadow_depth {L l : ℕ} (hg : P.GapDepth l) (hL : l+1 ≤ L) {ε : ℝ} (he : 0 < ε) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ {R : ℝ} (T : P.BackOrbit R) {a n : ℕ} {D : ℝ},
      a+L = n → 2*P.ρ n ≤ D → D ≤ P.ρ (a+1) → D ≤ T.τ (P.p (n+e)) →
      P.Shadows T a n (P.p (n+e)) ε := by
  let Q := P.b^L
  let B := P.chartCost l ^ (Q+1)
  have hp := zero_lt_one.trans_le (P.chartCost_one l)
  have hb : 0 < B := pow_pos hp _
  let η := min ε (P.chartWidth l) / B
  have hη : 0 < η := div_pos (lt_min he (P.chartWidth_pos l)) hb
  have hm : B * η = min ε (P.chartWidth l) := mul_div_cancel₀ _ hb.ne'
  obtain ⟨e, hd, h⟩ := P.backward_to_zero (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hη
  refine ⟨e, hd, ?_⟩
  intro R T a n D hn hD hr hτ u hu i hi
  have hd' := P.ρ_pos n
  have ha : 0 < D := by linarith
  have hu' := mem_closedBall.mp hu
  have hz := h T (show a+e ≤ n+e by omega) ha hτ hr u (by linarith)
  have hq : P.p n ≤ Q * P.p a := by
    rw [← hn, Nat.mul_comm Q]
    exact P.inv_period_bound a L
  have hs := P.propagate hg (show a+l+1 ≤ n by omega) hu hq hη.le
    (hm.trans_le (min_le_right _ _)) hz hi
  have hle := hi.trans ((strictMono_nat_of_lt_succ P.lt).monotone (Nat.le_add_right n e))
  have hmem : u ∈ ball c (T.τ (P.p (n+e))) := mem_ball.mpr (by linarith)
  have hy := T.iterate_add (j := P.p (n+e)-i) (k := i) (u := u)
    (by rwa [Nat.sub_add_cancel hle])
  rw [Nat.sub_add_cancel hle] at hy
  rw [hy] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (hm.trans_le (min_le_left _ _)) diam_nonneg)

end MandelbrotArea.Kurik.Rate.Phases
