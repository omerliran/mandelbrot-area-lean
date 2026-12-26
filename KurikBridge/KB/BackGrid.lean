module

public import KB.BackShrink
public import KB.PhaseInverseNest
public import KB.RateExponential

/-!
# A single grid for all surviving backward marks

Depth is chosen before the parameter, the number of blocks or the
surviving backward horizon. A positive residue avoids comparing a long
backward orbit directly to a forward orbit of the same length.
-/

@[expose] public section
noncomputable section
open Set Metric Function
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem short_residue {p q j : ℕ} (hq : 0 < q) (hp : p ∣ q) (hj : 0 < j) (hd : p ∣ j) :
    ∃ k i : ℕ, 0 < k ∧ k ≤ j ∧ i + k = q ∧ p ∣ i ∧ p ∣ k ∧ i + p ≤ q ∧ q ∣ i+j := by
  let k := (j-1)%q + 1
  have hk : 0 < k := Nat.succ_pos _
  have hkj : k ≤ j := by have := Nat.mod_le (j-1) q; unfold k; omega
  have hkq : k ≤ q := Nat.mod_lt _ hq
  have hc : k ≡ j [MOD q] := by
    simpa only [Nat.sub_add_cancel hj] using (Nat.mod_modEq (j-1) q).add_right 1
  let i := q - k
  have he : i + k = q := Nat.sub_add_cancel hkq
  have hdiv : q ∣ i+j := Nat.modEq_zero_iff_dvd.mp
    ((hc.symm.add_left i).trans (by rw [he]; exact (dvd_refl q).modEq_zero_nat))
  have hi := (Nat.dvd_add_iff_left hd).mpr (hp.trans hdiv)
  have hk' := (Nat.dvd_add_iff_right hi).mpr (show p ∣ i + k by rwa [he])
  exact ⟨k, i, hk, hkj, he, hi, hk', (Nat.add_le_add_left (Nat.le_of_dvd hk hk') i).trans_eq he,
    hdiv⟩

namespace Phases

variable {c : ℂ} (P : Phases c)

theorem refinement {δ : ℝ} (hd : 0 < δ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ a m i, a+e ≤ m → diam (P.X m i) ≤ δ * diam (P.X a i) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hd (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨k * P.h + 1, by omega, fun a m i hm => ?_⟩
  have hl : a+k*P.h ≤ m := by omega
  exact (diam_mono (P.inv_phase_sub hl i) (P.compact _ _).isBounded).trans
    ((P.phase_decay_pow a k i).trans (mul_le_mul_of_nonneg_right hk.le diam_nonneg))

theorem backward_to_zero {θ ε : ℝ} (ht : 0 ≤ θ) (ht' : θ < 1) (he : 0 < ε) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ {R : ℝ} (T : P.BackOrbit R) {a m : ℕ} {D : ℝ},
      a+e ≤ m → 0 < D → D ≤ T.τ (P.p m) → D ≤ P.ρ (a+1) →
      ∀ u : ℂ, dist u c ≤ θ*D → ‖T.y (P.p m) u‖ ≤ ε * diam (P.X a 0) := by
  obtain ⟨δ, hd, hs⟩ := P.moving_small ht ht' he
  obtain ⟨e, he, h⟩ := P.refinement hd
  refine ⟨e, he, ?_⟩
  intro R T a m D hm hD htau hr u hu
  have hb := (hs T hD htau hr hu _ le_rfl (P.inv_period_dvd (show a ≤ m by omega))).1
    0 (Nat.zero_le _) (dvd_zero _)
  rw [P.back_zero, T.y_zero, sub_zero, sub_zero] at hb
  exact hb ((P.back_period_bounds m).2.trans (h a m 0 hm))

theorem backward_to_forward {θ ε : ℝ} (ht : 0 ≤ θ) (ht' : θ < 1) (he : 0 < ε) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ {R : ℝ} (T : P.BackOrbit R) {a m N : ℕ} {D : ℝ},
      a+e ≤ m → 0 < D → D ≤ T.τ N → D ≤ P.ρ m →
      ∀ j, 0 < j → j ≤ N → P.p a ∣ j →
        ∃ i, P.p a ∣ i ∧ i+P.p a ≤ P.p m ∧ P.p m ∣ i+j ∧
          (P.p m ∣ j → i = 0) ∧
          ∀ u : ℂ, dist u c ≤ θ * D → ‖T.y j u - x u i‖ ≤ ε * diam (P.X a 0) := by
  obtain ⟨δ, hd, hs⟩ := P.moving_small ht ht' (half_pos he)
  obtain ⟨e, he', h⟩ := P.refinement hd
  refine ⟨e, he', ?_⟩
  intro R T a m N D hm hD htau hr j hj hj' hjp
  obtain ⟨k, i, hk, hkj, heq, hi, hkp, hip, hdiv⟩ :=
    short_residue (P.positive_period m) (P.inv_period_dvd (by omega)) hj hjp
  have hk' : P.back k ∈ P.X m i := P.back_mem (by rw [heq])
  have hj'' : P.back j ∈ P.X m i := P.back_mem hdiv
  have hdiam := h a m i hm
  rw [P.congr a i 0 hi.modEq_zero_nat] at hdiam
  have hab : ‖P.back j - P.back k‖ ≤ δ * diam (P.X a 0) := by
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem (P.compact _ _).isBounded hj'' hk').trans hdiam
  have hbc : ‖P.back k - x c i‖ ≤ δ * diam (P.X a 0) := by
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem (P.compact _ _).isBounded hk' (P.mem m i)).trans hdiam
  refine ⟨i, hi, hip, hdiv, ?_, ?_⟩
  · intro hv
    by_contra! hn
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((Nat.dvd_add_iff_left hv).mpr hdiv)
    omega
  · intro u hu
    have h' := hs T hD htau (hr.trans (P.ρ_antitone (show a+1 ≤ m by omega))) hu
    have h₁ := (h' j hj' hjp).1 k (hkj.trans hj') hkp hab
    have h₂ := (h' k (hkj.trans hj') hkp).2 m hr i hi (by omega) heq.le hbc
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T.y k u) _).trans ?_
    linarith only [h₁, h₂]

end Phases
end MandelbrotArea.Kurik.Rate
