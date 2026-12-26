module

public import KB.RateContradiction

/-!
# Geometric contraction along the bounded satellite tower

A single block length and factor work simultaneously for every starting
level at least three and every integrable simple-pole witness on its
marked orbit. Neither the complex moment nor the initial mass is fixed.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open MLC.Quad (push)
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases

variable {c : ℂ} (P : Phases c)

theorem no_tests (t : ∀ i : ℕ, P.Test i) : False := by
  obtain ⟨φ, A, q, hs, hl⟩ := P.observer_limit
    (N := fun i => (t i).n) (T := fun i => P.p ((t i).n + i) - P.p (t i).n)
    (L := fun i => (t i).L) (z := fun i => (t i).z) (δ := fun i => (1/2:ℝ)^i)
    (Q := fun i => (t i).Q) (D := fun i => (t i).D)
    (fun i => (t i).witness) (fun i => (t i).integrable)
    (fun i => (t i).defect) (fun i => (t i).obs)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  let S : P.Sample := ⟨φ, hs, fun i => t (φ i), A, q, hl⟩
  obtain ⟨H⟩ := S.locate
  obtain ⟨J⟩ := H.landing
  exact J.impossible

theorem uniform_unit_loss :
    ∃ d : ℕ, 0 < d ∧ ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
      ∀ (n : ℕ) (L : ℂ) (Q : ℂ → ℂ), 3 ≤ n → Witness c (P.p n) L Q →
        Integrable Q → mass Q = 1 → mass ((push c)^[P.p (n+d) - P.p n] Q) ≤ κ := by
  by_contra! hf
  have ht (i : ℕ) : Nonempty (P.Test i) := by
    let ε := (1/2 : ℝ)^(i+1)
    have he : 0 < ε := by unfold ε; positivity
    have he' : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨n, L, Q, hn, hw, hi, hm, hh⟩ :=
      hf (i+1) (by omega) (1-ε) (sub_nonneg.mpr he') (sub_lt_self _ he)
    have hmono : P.p (n+i) - P.p n ≤ P.p (n+(i+1)) - P.p n :=
      Nat.sub_le_sub_right ((strictMono_nat_of_lt_succ P.lt).monotone (by omega)) _
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmono
    rw [hk, Nat.add_comm _ k, iterate_add_apply] at hh
    have hq := iterate_push_data c hw.measurable_of_poles hi (P.p (n+i) - P.p n)
    have hq' := hh.trans_le (iterate_push_data c hq.1 hq.2.1 k).2.2
    have hδ : ε ≤ (1/2:ℝ)^i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    obtain ⟨D, z, hD, hz, hb, hfar⟩ := P.exists_push_observer n hw hi hm
      (P.p (n+i)-P.p n) (by positivity : 0 < (1/2:ℝ)^i) (by linarith only [hq', hδ])
    exact ⟨⟨n, L, Q, D, z, hn, hw, hi, hm, hD, hz, hb, hfar⟩⟩
  exact P.no_tests (fun i => Classical.choice (ht i))

theorem uniform_loss :
    ∃ d : ℕ, 0 < d ∧ ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
      ∀ (n : ℕ) (L : ℂ) (Q : ℂ → ℂ), 3 ≤ n → Witness c (P.p n) L Q →
        Integrable Q → mass ((push c)^[P.p (n+d) - P.p n] Q) ≤ κ * mass Q := by
  obtain ⟨d, hd, κ, hk, hk', h⟩ := P.uniform_unit_loss
  refine ⟨d, hd, κ, hk, hk', fun n L Q hn hw hi => ?_⟩
  have hm : 0 ≤ mass Q := integral_nonneg (fun z => norm_nonneg (Q z))
  rcases hm.eq_or_lt with hz | hp
  · refine (iterate_push_data c hw.measurable_of_poles hi _).2.2.trans ?_
    rw [← hz, mul_zero]
  let a : ℂ := (mass Q : ℂ)⁻¹
  have ha : ‖a‖ = (mass Q)⁻¹ := by
    simp only [a, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hu := h n _ _ hn (hw.mul_left a) (hi.const_mul a)
    (by rw [mass_mul_left, ha, inv_mul_cancel₀ hp.ne'])
  rw [iterate_mul_left, mass_mul_left, ha, inv_mul_le_iff₀ hp, mul_comm] at hu
  exact hu

theorem block_contraction : ∃ d : ℕ, 0 < d ∧ ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ P.BlockLoss d κ := by
  obtain ⟨d, hd, κ, hk, hk', h⟩ := P.uniform_unit_loss
  refine ⟨d, hd, κ, hk, hk', ?_⟩
  by_contra hf
  obtain ⟨m, L, Q, hm, hw, hi, hu, hb⟩ := P.unit_counterexample hf
  exact hb.not_ge (h m L Q hm hw hi hu)

end MandelbrotArea.Kurik.Rate.Phases
