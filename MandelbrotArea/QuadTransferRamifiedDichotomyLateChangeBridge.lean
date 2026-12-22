module

public import MandelbrotArea.QuadTransferSynchronizedRadiusSpanBridge

/-!
# Pass 85: Clear-Stopping Nullity, First-Landing Record Dichotomies, `Ramified.alternative` Reductions, and Universal Late-Change Stability

Bridges prebuilt `RamifiedDichotomy` and `RamifiedLateChange` directly onto
`Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_clear_stopping_component_null`: zero-area elimination inside
   `InfiniteReturns` of parameters admitting arbitrarily small `Slow` landings
   stopped by a component `H` with `n ≤ 2 * period H + N` and a clear disk
   `clear (central H).val (ε * dist c (central H).val) (period H - 1 - N)`.
2. `coreExceptional_first_landing_record_dichotomy`: on every `InfiniteReturns c`
   in `coreExceptional`, small `First c z n` landings exist and every sufficiently
   small `First c z n` satisfies `A < ‖mulAt c z n‖ ∨ Pair c z n N ε`.
3. `infiniteReturns_first_landing_no_pair_null`: zero-area elimination inside
   `InfiniteReturns` of parameters admitting arbitrarily small `First` landings
   with `‖mulAt c z n‖ ≤ A` and `¬ Pair c z n N ε`.
4. `coreExceptional_ramified_alternative_nearby_or_pair`: universal constants
   `κ, β, L, u, K > 0` forcing infinitely many paired small samples on every
   `InfiniteReturns ∩ coreExceptional` parameter to satisfy `Nearby c i m r ∨
   (‖g 0‖ < δ ∧ Pair c (g 0) (i + 1) N ε)`.
5. `infiniteReturns_ramified_alternative_obstruction_null`: zero-area elimination
   inside `InfiniteReturns` of parameters eventually violating both `Nearby` and
   `Pair` along all paired small samples.
6. `infiniteReturns_late_change_universal_stability`: unconditional universal
   step-stability (`late_change`) and prefix-propagation (`change_test`) of
   stopping radii across all `InfiniteReturns` parameters.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferRamifiedDichotomyLateChangeBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Schottky

/-- **Zero-area elimination of clear-stopping `Slow` landings inside `InfiniteReturns`:** -/
public theorem infiniteReturns_clear_stopping_component_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (N : ℕ) (A B ε : ℝ), 0 < A ∧ 1 ≤ B ∧ 0 < ε ∧
        ∀ δ : ℝ, 0 < δ → ∃ n z H, ‖z‖ < δ ∧ Slow c z n A B ∧ Stops c z n H ∧
          n ≤ 2 * period H + N ∧
          clear (central H).val (ε * dist c (central H).val) (period H - 1 - N)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hc, N, A, B, ε, hA, hB, hε, hclear⟩
  exact ⟨hc, Ramified.sufficient hc N hA hB hε hclear⟩

/-- **First-landing record dichotomy on `InfiniteReturns ∩ coreExceptional`:**
Small `First c z n` landings exist, and every sufficiently small `First c z n`
satisfies either `A < ‖mulAt c z n‖` or `Ramified.Pair c z n N ε`. -/
public theorem coreExceptional_first_landing_record_dichotomy {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    (N : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (∃ n z, First c z n ∧ ‖z‖ < δ) ∧
      ∀ {n : ℕ} {z : ℂ}, First c z n → ‖z‖ < δ →
        A < ‖mulAt c z n‖ ∨ Pair c z n N ε :=
  Ramified.record hinf hc.2.2.2.2.2.2 N hA hε

/-- **Zero-area elimination of bounded-derivative `First` landings without a rival `Pair`:** -/
public theorem infiniteReturns_first_landing_no_pair_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (N : ℕ) (A ε : ℝ), 0 < A ∧ 0 < ε ∧
        ∀ δ : ℝ, 0 < δ → ∃ n z, First c z n ∧ ‖z‖ < δ ∧
          ‖mulAt c z n‖ ≤ A ∧ ¬ Pair c z n N ε} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, N, A, ε, hA, hε, hno⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨δ, hδ, _, hrec⟩ := Ramified.record hinf hna N hA hε
  obtain ⟨n, z, hfirst, hlt, hmul, hnp⟩ := hno δ hδ
  rcases hrec hfirst hlt with hgt | hpair
  · exact hgt.not_ge hmul
  · exact hnp hpair

/-- **`Ramified.alternative` reduced on `coreExceptional`:**
With universal constants `κ, β, L, u, K > 0`, every `InfiniteReturns ∩ coreExceptional`
parameter admits infinitely many small paired samples satisfying either `Nearby c i m r`
or `‖g 0‖ < δ ∧ Pair c (g 0) (i + 1) N ε`. -/
public theorem coreExceptional_ramified_alternative_nearby_or_pair :
    ∃ κ β L u K : ℝ, 0 < κ ∧ 0 < β ∧ 0 < L ∧ 0 < u ∧ 0 < K ∧
      ∀ {c : ℂ}, Renorm.InfiniteReturns c → c ∈ coreExceptional →
        ∀ δ : ℝ, 0 < δ → ∀ (N m : ℕ) (r ε : ℝ), 0 < r → r ≤ 1 → 0 < ε →
          ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ Sample c i κ β L ∧
            ∃ g, Paired c i u K g ∧
              (Nearby c i m r ∨ (‖g 0‖ < δ ∧ Pair c (g 0) (i + 1) N ε)) := by
  obtain ⟨κ, β, L, u, K, hκ, hβ, hL, hu, hK, halt⟩ := Ramified.alternative
  refine ⟨κ, β, L, u, K, hκ, hβ, hL, hu, hK, fun hinf hc δ hδ N m r ε hr0 hr1 hε ↦ ?_⟩
  refine (halt _ hinf δ hδ N m r ε hr0 hr1 hε).mono ?_
  rintro i ⟨hcrit, hsamp, g, hpair, hdisj⟩
  refine ⟨hcrit, hsamp, g, hpair, ?_⟩
  rcases hdisj with hamp | hrest
  · exact (hc.2.2.2.2.2.2 hamp).elim
  · exact hrest

/-- **Zero-area elimination of parameters violating `Nearby ∨ Pair` along paired small samples:** -/
public theorem infiniteReturns_ramified_alternative_obstruction_null :
    ∃ κ β L u K : ℝ, 0 < κ ∧ 0 < β ∧ 0 < L ∧ 0 < u ∧ 0 < K ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧
        ∃ (δ r ε : ℝ) (N m : ℕ), 0 < δ ∧ 0 < r ∧ r ≤ 1 ∧ 0 < ε ∧
          ∀ᶠ i : ℕ in atTop, ‖critical i c‖ < δ → Sample c i κ β L →
            ∀ g, Paired c i u K g →
              ¬ Nearby c i m r ∧ ¬ (‖g 0‖ < δ ∧ Pair c (g 0) (i + 1) N ε)} = 0 := by
  obtain ⟨κ, β, L, u, K, hκ, hβ, hL, hu, hK, halt⟩ := Ramified.alternative
  refine ⟨κ, β, L, u, K, hκ, hβ, hL, hu, hK, measure_mono_null ?_ infiniteReturns_ample_null⟩
  rintro c ⟨hinf, δ, r, ε, N, m, hδ, hr0, hr1, hε, hev⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨i, ⟨hcrit, hsamp, g, hpair, hdisj⟩, hno⟩ :=
    ((halt c hinf δ hδ N m r ε hr0 hr1 hε).and_eventually hev).exists
  rcases hdisj with hamp | hnb | hpr
  · exact hna hamp
  · exact (hno hcrit hsamp g hpair).1 hnb
  · exact (hno hcrit hsamp g hpair).2 hpr

/-- **Universal unconditional step-stability and prefix-propagation of stopping radii on `InfiniteReturns`:** -/
public theorem infiniteReturns_late_change_universal_stability :
    (∀ {j : ℕ} {ε : ℝ}, 0 < j → 0 < ε →
      ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∀ {c z : ℂ} {n : ℕ}, Renorm.InfiniteReturns c →
        j + 1 < n → (quad c)^[n] z = 0 → ‖z‖ < b →
        Ramified.radius c z n j ≤ (1 + δ) * reach c z n →
        Ramified.radius c z n (j + 1) ≤ (1 + ε) * Ramified.radius c z n j) ∧
    (∀ (j : ℕ) {ε : ℝ}, 0 < ε →
      ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∀ {c z : ℂ} {n : ℕ}, Renorm.InfiniteReturns c →
        j < n → (quad c)^[n] z = 0 → ‖z‖ < b →
        Ramified.radius c z n 1 ≤ (1 + δ) * reach c z n →
        Ramified.radius c z n j ≤ (1 + ε) * reach c z n) :=
  ⟨fun hj hε ↦ Ramified.late_change hj hε, fun j _ hε ↦ Ramified.change_test j hε⟩

end
end MandelbrotArea.Periods.QuadTransferRamifiedDichotomyLateChangeBridge
