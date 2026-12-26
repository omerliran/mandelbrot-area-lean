module

public import KB.SecantContradiction

/-!
# A backward radius drops near every sufficiently late record

The offsets L and e are independent of the record. No lower bound
on the frequency of the records is used.
-/

@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

theorem record_ratio {γ : ℝ} {m t n : ℕ} (hg : 1 < γ) (hn : m+t = n) (h : P.Record γ n) :
    P.ρ n ≤ P.ρ m / γ^t := by
  have hp := zero_lt_one.trans hg
  have hh := h m (by omega)
  rw [← hn, pow_add, mul_assoc] at hh
  rw [← hn, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos hp _)).mp hh

theorem record_drop {γ : ℝ} (hg : 1 < γ) :
    ∃ L e : ℕ, 1 ≤ L ∧ 1 ≤ e ∧ ∀ m n, m+L = n → P.Record γ n →
      ∀ T : P.BackOrbit (P.ρ (m+1)), T.τ (P.p (n+e)) < P.ρ (m+1) / 2 := by
  obtain ⟨l, hl⟩ := P.gap_depth
  obtain ⟨S, hS, hb⟩ := point_bound (P.A/P.δ)
  obtain ⟨t, ht, hh, hs⟩ := choose_log_gap hg (zero_lt_one.trans_le P.one) P.pos
    (by linarith : 0 < 2*S+1) l
  obtain ⟨e, he, hshadow⟩ := P.shadow_depth hl (by omega : l+1 ≤ t+1)
    (div_pos (P.separation_pos t) (by norm_num : (0:ℝ) < 128))
  refine ⟨t+1, e, by omega, he, fun m n hn hr T => ?_⟩
  have heq : m+1+t = n := by omega
  have h1 := P.record_ratio hg heq hr
  have hp := P.ρ_pos (m+1)
  have hρ : P.ρ n ≤ 4/γ^t * (P.ρ (m+1)/2/2) := h1.trans_eq (by ring)
  have h2 : P.ρ n ≤ 1/16 * P.ρ (m+1) := by
    linarith only [hρ, mul_le_mul_of_nonneg_right hh hp.le]
  by_contra! hτ
  have h := hshadow T hn (by linarith only [h2, hp] : 2*P.ρ n ≤ P.ρ (m+1)/2)
    (half_lt_self hp).le hτ
  have hN := (strictMono_nat_of_lt_succ P.lt).monotone (Nat.le_add_right n e)
  exact P.no_shadow T heq hN (P.inv_period_dvd (by omega)) hb (hh.trans (by norm_num))
    hs (half_pos hp) hρ ((div_le_iff₀ hp).mpr h2) hτ h

end MandelbrotArea.Kurik.Rate.Phases
