module

public import MandelbrotArea.QuadTransferRecurrentOscillationBarrierBridge
public import MandelbrotArea.ComplexDivergence
public import MandelbrotArea.OptimalOrbit

/-!
# Pass 49: Pointwise Half-A Empty-Set Collapse via `ComplexDivergence.local_divergence` & Unconditional `Optimal` Low-Scale Bounds

This module upgrades Pass 48's a.e. Half-A oscillation theorems to **pointwise** results (zero
exceptional null set!) using `Renorm.Contraction.local_divergence` and proves unconditional
polynomial `Pushforward.condition` / `‖critical n c‖` bounds at every `Low c C n` scale
(covering **both** Half A and Half B!) using `Renorm.Visits.Optimal.returns`:

- **Pointwise recurrence & Half-A collapse (no a.e. null set!):**
  1. `infiniteReturns_frequently_eligible_small_critical`: for EVERY `c : ℂ` with
     `InfiniteReturns c` and every `ε > 0`, `∃ᶠ i in atTop, Eligible c i ∧ ‖critical i c‖ ≤ ε`.
  2. `infiniteReturns_frequently_small_critical`: pointwise `∀ ε > 0, ∃ᶠ i, ‖critical i c‖ < ε`.
  3. `infiniteReturns_halfA_oscillation_pointwise`: for EVERY `c : ℂ` with `InfiniteReturns c`
     and `∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`, `‖dyn c n‖` is unbounded (`∀ M, ∃ᶠ n, M < ‖dyn c n‖`)
     while returning infinitely often to `Low c C n` (`‖dyn c n‖ ≤ C`).
  4. `infiniteReturns_halfA_bounded_dyn_empty` (**strict empty-set theorem**):
     `{c : ℂ | InfiniteReturns c ∧ (∃ η > 0, ∀ m, η ≤ ‖dyn c m‖) ∧ (∃ M, ∀ n, ‖dyn c n‖ ≤ M)} = ∅`.
  5. `infiniteReturns_bounded_dyn_implies_inf_dyn_zero`: for EVERY `c : ℂ`, `InfiniteReturns c`
     with bounded `‖dyn c n‖` unconditionally satisfies `inf_m ‖dyn c m‖ = 0` (Half B).
- **Unconditional `Optimal` polynomial bounds (both Half A and Half B!):**
  6. `infiniteReturns_total_invDyn_poly_bound`:
     `Pushforward.total n (Pushforward.invDyn c) ≤ ((n : ℝ) + 1) ^ (Optimal.exponent + 1)`.
  7. `infiniteReturns_low_condition_and_critical_poly_bound`: at every `Low c C n` (`1 ≤ C`),
     `Pushforward.condition c n ≤ C * ((n : ℝ) + 1) ^ (Optimal.exponent + 1)` and
     `1 / (32 * C * ((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ≤ ‖critical n c‖`.
  8. `infiniteReturns_not_ample_dichotomy_v6`: **pointwise** exhaustive dichotomy on
     `InfiniteReturns c ∧ ¬Ample c` combining Half A's unconditional wild oscillation with
     Half B's dual `Sublevel.piece` witness, diverging radial barrier product, and unconditional
     polynomial `Low`-scale critical lower bound.

All results are strictly honest: unconditional `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
remains open.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Renorm.Recurrence Renorm.Contraction

/-- **Pointwise recurrence (no a.e. null set!):** For every `c : ℂ` with `InfiniteReturns c`
and every `ε > 0`, there are infinitely many `Eligible` indices `i` with
`‖critical i c‖ ≤ ε`. -/
public theorem infiniteReturns_frequently_eligible_small_critical {c : ℂ}
    (s : InfiniteReturns c) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ i : ℕ in atTop, Eligible c i ∧ ‖critical i c‖ ≤ ε := by
  by_contra hno
  rw [not_frequently, eventually_atTop] at hno
  obtain ⟨N, hN⟩ := hno
  let u : ℕ → ℝ := fun i ↦ if i < N then ‖(dyn c (i + 1))⁻¹‖ else 0
  have hsum : Summable u := summable_of_ne_finset_zero (s := Finset.range N) fun i hi ↦ by
    have hge : ¬i < N := by simpa [Finset.mem_range] using hi
    simp [u, hge]
  refine local_divergence s hε (u := u) (fun i hel hle ↦ ?_) hsum
  have hlt : i < N := by
    by_contra hge
    exact hN i (Nat.le_of_not_lt hge) ⟨hel, hle⟩
  simp [u, hlt]

/-- **Pointwise small critical returns:** For every `c : ℂ` with `InfiniteReturns c` and every
`ε > 0`, `∃ᶠ i in atTop, ‖critical i c‖ < ε`. -/
public theorem infiniteReturns_frequently_small_critical {c : ℂ}
    (s : InfiniteReturns c) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < ε :=
  (infiniteReturns_frequently_eligible_small_critical s (half_pos hε)).mono fun _ h ↦
    lt_of_le_of_lt h.2 (half_lt_self hε)

/-- **Pointwise Half-A oscillation:** For every `c : ℂ` with `InfiniteReturns c` and
`∃ η > 0, ∀ m, η ≤ ‖dyn c m‖`, `‖dyn c n‖` is unbounded (`∀ M, ∃ᶠ n, M < ‖dyn c n‖`) while
returning infinitely often to `Low c C n` (`‖dyn c n‖ ≤ C`). -/
public theorem infiniteReturns_halfA_oscillation_pointwise {c : ℂ} {η : ℝ}
    (s : InfiniteReturns c) (hη : 0 < η) (hlower : ∀ m : ℕ, η ≤ ‖dyn c m‖) :
    (∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M < ‖dyn c n‖) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∃ᶠ n : ℕ in atTop, Low c C n ∧ ‖dyn c n‖ ≤ C) :=
  halfA_dyn_unbounded_of_small_returns s hη hlower
    (fun _ hε ↦ infiniteReturns_frequently_small_critical s hε)

/-- **Strict empty-set theorem (pointwise upgrade of Pass 48's null theorem):**
No `InfiniteReturns` parameter can have `‖dyn c n‖` bounded both away from `0` and above. -/
public theorem infiniteReturns_halfA_bounded_dyn_empty :
    {c : ℂ | InfiniteReturns c ∧
      (∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
      (∃ M : ℝ, ∀ n : ℕ, ‖dyn c n‖ ≤ M)} = ∅ := by
  ext c
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨s, ⟨η, hη, hlower⟩, ⟨M, hM⟩⟩
  obtain ⟨n, hn⟩ := ((infiniteReturns_halfA_oscillation_pointwise s hη hlower).1 M).exists
  exact hn.not_ge (hM n)

/-- **Pointwise collapse of bounded-derivative parameters into Half B:**
For every `c : ℂ`, `InfiniteReturns c` with bounded `‖dyn c n‖` implies
`inf_m ‖dyn c m‖ = 0`. -/
public theorem infiniteReturns_bounded_dyn_implies_inf_dyn_zero {c : ℂ}
    (s : InfiniteReturns c) (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖dyn c n‖ ≤ M) :
    ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
  obtain ⟨M, hM⟩ := hbdd
  intro η hη
  by_contra hall
  push Not at hall
  obtain ⟨n, hn⟩ := ((infiniteReturns_halfA_oscillation_pointwise s hη hall).1 M).exists
  exact hn.not_ge (hM n)

/-- **Unconditional polynomial `total (invDyn c)` bound (both Half A and Half B):**
Using `Optimal.returns`, `Pushforward.total n (Pushforward.invDyn c) ≤ (n + 1) ^ (exponent + 1)`. -/
public theorem infiniteReturns_total_invDyn_poly_bound {c : ℂ}
    (s : InfiniteReturns c) (n : ℕ) :
    Pushforward.total n (Pushforward.invDyn c) ≤
      ((n : ℝ) + 1) ^ (Optimal.exponent + 1) := by
  have hexp : 0 ≤ Optimal.exponent := Optimal.exponent_pos.le
  unfold Pushforward.total Pushforward.invDyn
  calc
    ∑ k ∈ Finset.range (n + 1), ‖(dyn c k)⁻¹‖
        ≤ ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) + 1) ^ Optimal.exponent := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
            have hklt : k < n + 1 := Finset.mem_range.mp hk
            exact_mod_cast (show k + 1 ≤ n + 1 by omega)
          exact (Optimal.returns s k).trans
            (Real.rpow_le_rpow (by positivity) hkn hexp)
    _ = ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) ^ Optimal.exponent := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((n : ℝ) + 1) ^ Optimal.exponent * ((n : ℝ) + 1) := by
          push_cast; ring
    _ = ((n : ℝ) + 1) ^ (Optimal.exponent + 1) := by
          rw [Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1), Real.rpow_one]

/-- **Unconditional polynomial `Low`-scale condition & critical lower bound (both Half A & B):**
At every `Low c C n` (`1 ≤ C`), `Pushforward.condition c n ≤ C * (n + 1) ^ (exponent + 1)` and
`1 / (32 * C * (n + 1) ^ (exponent + 1)) ≤ ‖critical n c‖`. -/
public theorem infiniteReturns_low_condition_and_critical_poly_bound {c : ℂ} {C : ℝ} {n : ℕ}
    (s : InfiniteReturns c) (hC : 1 ≤ C) (hlow : Low c C n) :
    Pushforward.condition c n ≤ C * ((n : ℝ) + 1) ^ (Optimal.exponent + 1) ∧
    1 / (32 * C * ((n : ℝ) + 1) ^ (Optimal.exponent + 1)) ≤ ‖critical n c‖ := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have htot := infiniteReturns_total_invDyn_poly_bound s n
  have hcond : Pushforward.condition c n ≤ C * ((n : ℝ) + 1) ^ (Optimal.exponent + 1) := by
    unfold Pushforward.condition
    exact mul_le_mul hlow.bounded htot
      (by unfold Pushforward.total; positivity) hCpos.le
  refine ⟨hcond, ?_⟩
  have hscale := Pushforward.scale_lower s (r := ‖critical n c‖) le_rfl hcond
  have hpow : 0 < ((n : ℝ) + 1) ^ (Optimal.exponent + 1) := Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < 32 * C * ((n : ℝ) + 1) ^ (Optimal.exponent + 1) := by positivity
  rw [div_le_iff₀ hden]
  linarith

/-- **Pointwise Exhaustive Dichotomy (v6)** on `InfiniteReturns c ∧ ¬Ample c` (no a.e. null set!):
- **Half A:** `∃ η > 0`, `∀ m, η ≤ ‖dyn c m‖`, `‖dyn c n‖` is unconditionally unbounded
  (`∀ M, ∃ᶠ n, M < ‖dyn c n‖`) while returning infinitely often to `Low c C n` (`‖dyn c n‖ ≤ C`),
  with strict disjointness `‖critical n c‖ < η / (2 * C) → C < ‖dyn c n‖ ∧ ¬Low c C n`.
- **Half B:** `inf_m ‖dyn c m‖ = 0`, and along `Low c C (n + 1)` (`1 ≤ C`, `1 ≤ B`):
  the `Surgery.Barrier.radial` product over `Surgery.Barrier.roots c (n + 1) B` diverges to `+∞`,
  `Sublevel.piece c (n + 1) B` contains both a `Barrier.roots` hyperbolic center and the
  `Sublevel.encounter` `center ∨ deep-record` witness, and
  `1 / (32 * C * (n + 2) ^ (Optimal.exponent + 1)) ≤ ‖critical (n + 1) c‖` holds unconditionally. -/
public theorem infiniteReturns_not_ample_dichotomy_v6 {c : ℂ}
    (s : InfiniteReturns c) (hnot : ¬Ample c) :
    (∃ η : ℝ, 0 < η ∧ (∀ m : ℕ, η ≤ ‖dyn c m‖) ∧
      (∀ M : ℝ, ∃ᶠ n : ℕ in atTop, M < ‖dyn c n‖) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∃ᶠ n : ℕ in atTop, Low c C n ∧ ‖dyn c n‖ ≤ C) ∧
      (∀ C : ℝ, 0 < C → ∀ n : ℕ, ‖critical n c‖ < η / (2 * C) →
        C < ‖dyn c n‖ ∧ ¬Low c C n)) ∨
    ((∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η) ∧
      (∀ C B : ℝ, 1 ≤ C → 1 ≤ B →
        (∀ M : ℝ, ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
          M < ∏ V ∈ Surgery.Barrier.roots c (n + 1) B,
            Surgery.Barrier.price (Surgery.Barrier.ratio c (n + 1) B V) ^ ((n + 1) / period V)) ∧
        (∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
          (∃ V : ↑components, V ∈ Surgery.Barrier.roots c (n + 1) B ∧
            period V ≤ n + 1 ∧ (central V).val ∈ Sublevel.piece c (n + 1) B ∧
            0 < Surgery.Barrier.ratio c (n + 1) B V) ∧
          (∃ x ∈ Sublevel.piece c (n + 1) B, ∃ i < n,
            ‖dyn x (n + 1)‖ < B ∧
            (∀ j < n, ‖critical i x‖ ≤ ‖critical j x‖) ∧
            ‖dyn x (i + 1)‖ ≤ 16000 * (2 * B + 1) ∧
            (dyn x (n + 1) = 0 ∨
              (0 < ‖dyn x n‖ ∧
                ∀ j < n, 2000 * (2 * B + 1) * ‖critical n x‖ < B * ‖critical j x‖)))) ∧
        (∀ n : ℕ, Low c C (n + 1) →
          1 / (32 * C * (((n + 1 : ℕ) : ℝ) + 1) ^ (Optimal.exponent + 1)) ≤
            ‖critical (n + 1) c‖))) := by
  by_cases hA : ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, η ≤ ‖dyn c m‖
  · obtain ⟨η, hη, hlower⟩ := hA
    obtain ⟨hunb, hlow_freq⟩ := infiniteReturns_halfA_oscillation_pointwise s hη hlower
    exact Or.inl ⟨η, hη, hlower, hunb, hlow_freq,
      fun C hC n hsm ↦ halfA_not_low_of_small_critical hC hlower hsm⟩
  · have hinf : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ‖dyn c m‖ < η := by
      intro η hη
      by_contra hall
      push Not at hall
      exact hA ⟨η, hη, hall⟩
    exact Or.inr ⟨hinf, fun C B hC hB ↦
      ⟨fun M ↦ low_barrier_radial_product_unbounded_of_inf_dyn_zero s hC
          (lt_of_lt_of_le zero_lt_one hB) hinf,
       low_piece_dual_witness_of_inf_dyn_zero_of_not_ample s hnot hC hB hinf,
       fun n hlow ↦ (infiniteReturns_low_condition_and_critical_poly_bound s hC hlow).2⟩⟩

end
end MandelbrotArea.Periods
