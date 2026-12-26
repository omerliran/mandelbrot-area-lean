module

public import KB.MovingCharts

/-!
# Propagating a small displacement across complete and partial blocks

The cost depends on the difference of the two levels. In particular it
is independent of the periods themselves and the starting parameter.
-/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c u z : ℂ} (P : Phases c) {a d i j k l : ℕ}

theorem central_diam {a j : ℕ} (h : P.p a ∣ j) : diam (P.X a j) = P.rad a := by
  rw [P.inv_phase_central h, rad]

theorem next_block (had : a ≤ d) (hj : P.p a ∣ j) (h : j < P.p d) :
    j + P.p a ≤ P.p d := by
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub (P.inv_period_dvd had) hj)
  omega

theorem propagate (hg : P.GapDepth l) (hdepth : a+l+1 ≤ d)
    (hu : u ∈ closedBall c (P.ρ d)) {Q : ℕ} (hq : P.p d ≤ Q * P.p a)
    {ε : ℝ} (he : 0 ≤ ε) (hsmall : P.chartCost l ^ (Q+1) * ε ≤ P.chartWidth l)
    (hz : ‖z‖ ≤ ε * P.rad a) (h : i ≤ P.p d) :
    dist ((f u)^[i] z) (x u i) ≤ P.chartCost l ^ (Q+1) * ε * diam (P.X a i) := by
  have hk := P.chartCost_one l
  have hk' := zero_lt_one.trans_le hk
  have hp := P.positive_period a
  have hr := P.rad_pos a
  have had : a ≤ d := by omega
  have hlevel {n : ℕ} (hn : n * P.p a ≤ P.p d) : n ≤ Q :=
    Nat.le_of_mul_le_mul_right (hn.trans hq) hp
  have hcost {n : ℕ} (hn : n ≤ Q+1) : P.chartCost l ^ n * ε ≤ P.chartCost l ^ (Q+1) * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hn) he
  have block (n : ℕ) (hn : n * P.p a ≤ P.p d) :
      dist ((f u)^[n * P.p a] z) (x u (n * P.p a)) ≤ P.chartCost l ^ n * ε * P.rad a := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [Nat.succ_mul] at hn ⊢
      have hn' : n * P.p a ≤ P.p d := by omega
      have hs := P.from_mark hg hdepth (dvd_mul_left _ n) hn (le_refl (P.p a)) hu
        (by positivity) ((hcost ((hlevel hn').trans (Nat.le_succ _))).trans hsmall) (ih hn')
      rw [P.central_diam (dvd_refl _), ← mul_assoc, ← pow_succ'] at hs
      rw [show (f u)^[n * P.p a + P.p a] z =
        (f u)^[P.p a] ((f u)^[n * P.p a] z) by rw [Nat.add_comm, iterate_add_apply]]
      exact hs
  let n := i / P.p a
  let j := n * P.p a
  have hj : j ≤ i := Nat.div_mul_le_self i _
  have hjd := hj.trans h
  have hn : n ≤ Q := hlevel hjd
  have hjp : P.p a ∣ j := dvd_mul_left _ _
  rcases hj.eq_or_lt with hij | hij
  · rw [← hij, P.central_diam hjp]
    exact (block n hjd).trans (mul_le_mul_of_nonneg_right (hcost (by omega)) hr.le)
  let t := i % P.p a
  have heq : j+t = i := by
    unfold j n t
    rw [Nat.mul_comm, Nat.div_add_mod]
  have ht : t ≤ P.p a := (Nat.mod_lt _ hp).le
  have hs := P.from_mark hg hdepth hjp (P.next_block had hjp (hij.trans_le h)) ht hu
    (by positivity) ((hcost (by omega : n ≤ Q+1)).trans hsmall) (block n hjd)
  rw [← iterate_add_apply, show t + n * P.p a = i from (Nat.add_comm _ _).trans heq,
    heq, ← mul_assoc, ← pow_succ'] at hs
  have he' : P.X a t = P.X a i := (P.grid_congr hjp t).symm.trans (congrArg _ heq)
  rw [he'] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (hcost (by omega)) diam_nonneg)

end MandelbrotArea.Kurik.Rate.Phases
