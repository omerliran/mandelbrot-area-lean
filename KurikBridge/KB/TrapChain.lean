module

public import KB.MovingPropagation

/-!
# Propagation along a finite sequence of moving centers

A step can use any available chart at the given scale. In particular
the references on a backward orbit need not be forward orbit points.
-/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c u z : ℂ} (P : Phases c) {a m l b B : ℕ} {ε : ℝ}

def Tracks (a m l : ℕ) (u : ℂ) (Y : ℕ → ℂ) (b : ℕ) : Prop :=
  ∀ i < b, (f u)^[P.p a] (Y i) = Y (i+1) ∧
    ∃ j, P.p a ∣ j ∧ j + P.p a ≤ P.p m ∧
      dist (Y i) (x u j) ≤ P.chartWidth l / 2 * P.rad a

theorem follow (hg : P.GapDepth l) (hdepth : a+l+1 ≤ m) (hu : u ∈ closedBall c (P.ρ m))
    {Y : ℕ → ℂ} (h : P.Tracks a m l u Y b) (hb : b ≤ B)
    (he : 0 ≤ ε) (hε : P.chartCost l ^ B * ε ≤ P.chartWidth l/2)
    (hz : dist z (Y 0) ≤ ε * P.rad a) :
    dist ((f u)^[b * P.p a] z) (Y b) ≤ P.chartCost l ^ B * ε * P.rad a := by
  have hp := P.rad_pos a
  have hk := P.chartCost_one l
  have hk' := zero_lt_one.trans_le hk
  have hle (i : ℕ) (hi : i ≤ b) : P.chartCost l ^ i * ε ≤ P.chartCost l ^ B * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (hi.trans hb)) he
  have hstep (i : ℕ) (hi : i ≤ b) :
      dist ((f u)^[i * P.p a] z) (Y i) ≤ P.chartCost l ^ i * ε * P.rad a := by
    induction i with
    | zero => simpa using hz
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨hY, j, hj, hjm, hnear⟩ := h i hi
      have hY' : P.NearMark u a l j (Y i) :=
        hnear.trans (mul_le_mul_of_nonneg_right (half_lt_self (P.chartWidth_pos l)).le hp.le)
      have hs := (ih hi').trans (mul_le_mul_of_nonneg_right ((hle i hi').trans hε) hp.le)
      have hx : P.NearMark u a l j ((f u)^[i*P.p a] z) := by
        refine (dist_triangle _ (Y i) _).trans ?_
        linarith only [hnear, hs]
      have H := P.chart_lipschitz hg hdepth hj hjm (P.positive_period a) le_rfl hu
        hx hY' (by positivity) (ih hi')
      rw [hY, P.central_diam (dvd_refl _), ← mul_assoc, ← pow_succ'] at H
      rw [Nat.succ_mul, Nat.add_comm, iterate_add_apply]
      exact H
  exact (hstep b le_rfl).trans (mul_le_mul_of_nonneg_right (hle b le_rfl) hp.le)

end MandelbrotArea.Kurik.Rate.Phases
