module

public import KB.SecantDrop
public import KB.BackAlign

/-!
# Exact centers at arbitrarily small radii with uniform alignment

All depths, margins and block bounds are chosen before the upper bound
on the desired radius. This is the bridge from the weighted records
to the construction of a disk of attraction.
-/

@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

structure Cluster (l B : ℕ) (t : ℝ) where
  a : ℕ
  m : ℕ
  n : ℕ
  g : ℝ
  T : P.BackOrbit (P.ρ (m+1))
  H : T.Center (P.p m) n g
  depth : a+l+1 ≤ m
  count : H.k * P.p m + H.s ≤ B * P.p a
  near : T.Aligned H a t (P.chartWidth l / 2)

theorem small_record {γ : ℝ} (hg : 1 < γ)
    (h : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ n, N < n ∧ P.Record γ n ∧ γ^n * P.ρ n < ε)
    (L e : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ m, e ≤ m ∧ P.Record γ (m+L) ∧ P.ρ (m+1) < ε := by
  have hp := zero_lt_one.trans hg
  obtain ⟨k, _, _, hk⟩ := h 0 ε he
  obtain ⟨n, hn, hr, _⟩ := h (k+e+L) ε he
  refine ⟨n-L, by omega, by rwa [Nat.sub_add_cancel (show L ≤ n by omega)], ?_⟩
  exact ((P.ρ_antitone (show k ≤ n-L+1 by omega)).trans
    (le_mul_of_one_le_left (P.ρ_pos k).le (one_le_pow₀ hg.le))).trans_lt hk

theorem clusters (l : ℕ) :
    ∃ (B : ℕ) (t : ℝ), 1 < t ∧ ∀ ε : ℝ, 0 < ε →
      ∃ W : P.Cluster l B t, W.H.r < ε := by
  obtain ⟨γ, hγ, hr⟩ := P.hasRecords
  obtain ⟨L, e, _, _, hd⟩ := P.record_drop hγ
  let Q := P.b^(L+e)
  obtain ⟨g, hg, hq⟩ := small_factor Q
  let t := (1+g)/2
  have ht : 1 < t := by unfold t; linarith
  have ht' : t < g := by unfold t; linarith
  let η := min (P.chartWidth l / 2) (P.δ/2)
  have hη : 0 < η := lt_min (half_pos (P.chartWidth_pos _)) (half_pos P.pos)
  have hη' : η < 3/4 * P.δ :=
    (min_le_right _ _).trans_lt (by linarith [P.pos])
  obtain ⟨E, _, hA⟩ := P.align_center ht ht' hη hη'
  let M := max E (l+1)
  refine ⟨Q * P.b^M, t, ht, fun ε he => ?_⟩
  obtain ⟨m, hm, hrec, hsmall⟩ := P.small_record hγ hr L M he
  obtain ⟨T⟩ := P.back_orbit (P.ρ_pos (m+1))
  have hτ := hd m (m+L) rfl hrec T
  obtain ⟨n, hn⟩ := P.inv_period_dvd (show m ≤ m+L+e by omega)
  rw [Nat.mul_comm] at hn
  have hnp : 1 ≤ n := by
    have h := P.positive_period (m+L+e)
    rw [hn] at h
    exact Nat.pos_of_mul_pos_right h
  have hnq : n ≤ Q := by
    have hh := P.inv_period_bound m (L+e)
    rw [← Nat.add_assoc, hn, Nat.mul_comm (P.p m)] at hh
    exact Nat.le_of_mul_le_mul_right hh (P.positive_period m)
  have htau : T.τ (P.p m) = P.ρ (m+1) := by
    refine le_antisymm ((T.decreasing (Nat.zero_le _)).trans_eq T.τ_zero) ?_
    exact (T.survives_level le_rfl).trans (T.decreasing (P.lt m).le)
  rw [hn] at hτ
  obtain ⟨H⟩ := T.center_of_drop hg hq hnp hnq htau hτ
  let a := m-M
  have ham : a+M = m := Nat.sub_add_cancel hm
  have he₁ : E ≤ M := le_max_left _ _
  have he₂ : l+1 ≤ M := le_max_right _ _
  have hα := hA (T := T) (by omega : a+E ≤ m) (P.ρ_antitone (Nat.le_succ _)) H
  have hwide : η ≤ P.chartWidth l / 2 := min_le_left _ _
  have hbound := mul_le_mul_of_nonneg_right hwide (P.size a 0).le
  have halign : T.Aligned H a t (P.chartWidth l/2) := by
    refine ⟨hα.fwd, hα.bwd, hα.step, fun z hz => (hα.last z hz).trans hbound, ?_⟩
    intro j hj hj' hv
    obtain ⟨i, hi, hi', hx⟩ := hα.charts j hj hj' hv
    exact ⟨i, hi, hi', fun z hz => (hx z hz).trans hbound⟩
  have hcount : H.k * P.p m + H.s ≤ Q * P.b^M * P.p a := by
    have hh := P.inv_period_bound a M
    rw [ham, Nat.mul_comm] at hh
    refine (Nat.add_le_add_left H.hsp _).trans ?_
    rw [← Nat.succ_mul, Nat.mul_assoc Q]
    exact Nat.mul_le_mul (H.hn.trans_le hnq) hh
  refine ⟨⟨a, m, n, g, T, H, by omega, hcount, halign⟩, ?_⟩
  have hc := (T.decreasing (Nat.zero_le (H.k * P.p m))).trans_eq T.τ_zero
  exact ((le_mul_of_one_le_left H.pos.le hg.le).trans H.margin.le).trans_lt (hc.trans_lt hsmall)

end MandelbrotArea.Kurik.Rate.Phases
