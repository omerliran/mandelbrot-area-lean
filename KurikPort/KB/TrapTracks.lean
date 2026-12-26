module

public import KB.TrapChain
public import KB.SecantCenters

/-! # The two sequences of centers before and after the join -/

@[expose] public section
noncomputable section
open Set Function Metric MLC
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases.Cluster

variable {c u z : ℂ} {P : Phases c} {l B : ℕ} {t : ℝ} (W : P.Cluster l B t)

theorem parameters (hu : dist u c ≤ t * W.H.r) :
    u ∈ closedBall c (P.ρ W.m) ∧ u ∈ ball c (W.T.τ (W.H.k * P.p W.m)) :=
  ⟨mem_closedBall.mpr (hu.trans W.near.fwd), mem_ball.mpr (hu.trans_lt W.near.bwd)⟩

theorem forward_track {b : ℕ} (hb : W.H.s = (b+1) * P.p W.a) (u : ℂ) :
    P.Tracks W.a W.m l u (fun j => x u ((j+1)*P.p W.a)) b := by
  intro i hi
  have hm := Nat.mul_le_mul_right (P.p W.a) (Nat.succ_le_succ hi)
  rw [← hb, Nat.succ_mul] at hm
  constructor
  · change (f u)^[P.p W.a] (x u ((i+1)*P.p W.a)) = x u ((i+1+1)*P.p W.a)
    rw [Nat.succ_mul (i+1), x, x, ← iterate_add_apply, Nat.add_comm (P.p W.a)]
  · refine ⟨(i+1)*P.p W.a, dvd_mul_left _ _, hm.trans W.H.hsp, ?_⟩
    simp only [dist_self]
    exact (mul_pos (half_pos (P.chartWidth_pos l)) (P.rad_pos W.a)).le

theorem backward_track {b : ℕ} (hb : W.H.k * P.p W.m = b * P.p W.a)
    (hu : dist u c ≤ t * W.H.r) :
    P.Tracks W.a W.m l u (fun j => W.T.y (b*P.p W.a-j*P.p W.a) u) b := by
  intro i hi
  have hp := P.positive_period W.a
  have hm := Nat.mul_le_mul_right (P.p W.a) hi
  rw [Nat.succ_mul] at hm
  have hn : 0 < b*P.p W.a-i*P.p W.a := by omega
  have hj : b*P.p W.a-i*P.p W.a ≤ W.H.k * P.p W.m := hb ▸ Nat.sub_le _ _
  have hd := Nat.dvd_sub (dvd_mul_left (P.p W.a) b) (dvd_mul_left (P.p W.a) i)
  obtain ⟨j, hj', hle, hnear⟩ := W.near.charts _ hn hj hd
  refine ⟨?_, j, hj', hle, ?_⟩
  · have heq : b*P.p W.a-(i+1)*P.p W.a + P.p W.a = b*P.p W.a-i*P.p W.a := by
      rw [Nat.succ_mul]; omega
    have ht := W.T.iterate_add (j := b*P.p W.a-(i+1)*P.p W.a) (k := P.p W.a) (u := u)
      (by rw [heq]; exact W.T.down hj (W.parameters hu).2)
    rw [heq] at ht
    exact ht
  · rw [dist_eq_norm]
    exact hnear u hu

theorem forward (hl : P.GapDepth l) (hu : dist u c ≤ t * W.H.r)
    {r : ℝ} (hr : r ≤ P.chartWidth l)
    (hs : P.chartCost l ^ (B+1) * r^2 ≤ P.chartWidth l/2) (hz : ‖z‖ ≤ r * P.rad W.a) :
    dist ((f u)^[W.H.s] z) (x u W.H.s) ≤ P.chartCost l ^ (B+1) * r^2 * P.rad W.a := by
  obtain ⟨j, hj⟩ := W.near.step
  rw [Nat.mul_comm] at hj
  have hp := P.positive_period W.a
  have hjp : j ≠ 0 := by
    intro h
    have := W.H.hs
    rw [hj, h, zero_mul] at this
    omega
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjp
  have hcount := W.count
  rw [hj] at hcount
  have hb : b ≤ B := (Nat.le_succ b).trans
    (Nat.le_of_mul_le_mul_right ((Nat.le_add_left _ _).trans hcount) hp)
  have hd := (W.parameters hu).1
  have h₀ := P.from_zero hl W.depth hp le_rfl hd hr hz
  rw [P.central_diam (dvd_refl _)] at h₀
  have hk := zero_lt_one.trans_le (P.chartCost_one l)
  rw [pow_succ, mul_assoc] at hs
  have ht := P.follow hl W.depth hd (W.forward_track hj u) hb (by positivity) hs
    (z := (f u)^[P.p W.a] z) (by simpa only [zero_add, one_mul] using h₀)
  change dist ((f u)^[b*P.p W.a] ((f u)^[P.p W.a] z)) (x u ((b+1)*P.p W.a)) ≤ _ at ht
  rw [← iterate_add_apply, ← Nat.succ_mul, ← hj, ← mul_assoc, ← pow_succ] at ht
  exact ht

theorem backward (hl : P.GapDepth l) (hu : dist u c ≤ t * W.H.r)
    {ε : ℝ} (he : 0 ≤ ε) (hs : P.chartCost l ^ B * ε ≤ P.chartWidth l/2)
    (hz : dist z (W.T.y (W.H.k * P.p W.m) u) ≤ ε * P.rad W.a) :
    ‖(f u)^[W.H.k * P.p W.m] z‖ ≤ P.chartCost l ^ B * ε * P.rad W.a := by
  have hdiv := (P.inv_period_dvd (show W.a ≤ W.m by have := W.depth; omega)).trans
    (dvd_mul_left (P.p W.m) W.H.k)
  obtain ⟨b, hb⟩ := hdiv
  rw [Nat.mul_comm (P.p W.a) b] at hb
  have hcount := W.count
  rw [hb] at hcount
  have hle : b ≤ B := Nat.le_of_mul_le_mul_right
    ((Nat.le_add_right _ _).trans hcount) (P.positive_period W.a)
  have ht := P.follow hl W.depth (W.parameters hu).1 (W.backward_track hb hu) hle he hs
    (z := z) (by simpa only [zero_mul, Nat.sub_zero, hb] using hz)
  simpa only [Nat.sub_self, BackOrbit.y_zero, dist_zero_right, hb] using ht

end MandelbrotArea.Kurik.Rate.Phases.Cluster
