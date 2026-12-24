module

public import MandelbrotArea.QuadTransferRamifiedDichotomyLateChangeBridge

/-!
# Pass 86: Rival-Component, Period-Doubling, Competing-Gap, and Slow-Crowding Eliminations

Bridges prebuilt `RamifiedRival`, `RamifiedRivals`, and `RamifiedCrowding` directly onto
`Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_no_rival_stopping_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting arbitrarily small `Slow` landings stopped by `H` with no rival
   `G` (`Different H G n`) within `ε * dist c (central H).val`.
2. `infiniteReturns_clear_no_period_double_null`: zero-area elimination inside
   `InfiniteReturns` of parameters admitting arbitrarily small precritical landings stopped
   by `H` with a clear disk `clear (central H).val (ε * dist c (central H).val) (period H - 1 - N)`
   and no period-doubled rival `G` (`period G = 2 * period H`) within `ε * dist c (central H).val`.
3. `infiniteReturns_no_competing_gap_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting arbitrarily small `Slow` landings stopped by `H` with no rival `G`
   within `ε * dist c (central H).val` satisfying `period G + N < period H ∨
   (period G = 2 * period H ∧ 2 * period H + N < n)`.
4. `coreExceptional_two_avoid_finite_and_competing_gap`: on every `InfiniteReturns c` in
   `coreExceptional`, for every finite component set `T`, `N`, `A > 0`, `B ≥ 1`, `ε > 0`,
   sufficiently small `Slow` landings stopped by `H` avoid `T` together with a distinct
   rival `G ∉ T` AND carry a competing-gap rival `G'` within `ε * dist c (central H).val`.
5. `infiniteReturns_uncrowded_slow_pull_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting infinitely many `Slow` landings with radius `R > 0` where no
   holomorphic pullback `Pull c R n f` with `f c = z` exists and `¬ Compete c n (65 * R)`.
6. `coreExceptional_slow_crowding_and_local_score_bound`: combines forced holomorphic
   pullback OR `65 * R`-scale competition on `InfiniteReturns ∩ coreExceptional` with
   the universal `local_score_bound` for `Free` stoppings across all `InfiniteReturns`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferRamifiedRivalsCrowdingBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Schottky

/-- **Zero-area elimination of no-rival `Slow` stoppings inside `InfiniteReturns`:** -/
public theorem infiniteReturns_no_rival_stopping_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (A B ε : ℝ), 0 < A ∧ 1 ≤ B ∧ 0 < ε ∧
        ∀ δ : ℝ, 0 < δ → ∃ n z H, ‖z‖ < δ ∧ Slow c z n A B ∧ Stops c z n H ∧
          ∀ G : ↑components, Different H G n →
            ε * dist c (central H).val ≤ dist (central G).val (central H).val} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, B, ε, hA, hB, hε, hno⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨δ, hδ, hriv⟩ := Ramified.rival hinf hna hA hB hε
  obtain ⟨n, z, H, hlt, hslow, hstop, hfar⟩ := hno δ hδ
  obtain ⟨G, hdiff, hnear⟩ := hriv hlt hslow hstop
  exact hnear.not_ge (hfar G hdiff)

/-- **Zero-area elimination of clear stoppings lacking a period-doubled rival inside `InfiniteReturns`:** -/
public theorem infiniteReturns_clear_no_period_double_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (N : ℕ) (ε : ℝ), 0 < ε ∧
        ∀ r : ℝ, 0 < r → ∃ n z H, ‖z‖ < r ∧ (quad c)^[n] z = 0 ∧ Stops c z n H ∧
          clear (central H).val (ε * dist c (central H).val) (period H - 1 - N) ∧
          ∀ G : ↑components, period G = 2 * period H →
            ε * dist c (central H).val ≤ dist (central G).val (central H).val} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, N, ε, hε, hno⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨r, hr, hfd⟩ := Ramified.force_double hinf hna hε N
  obtain ⟨n, z, H, hlt, hzero, hstop, hclear, hfar⟩ := hno r hr
  obtain ⟨G, hper, hnear⟩ := hfd hlt hzero hstop hclear
  exact hnear.not_ge (hfar G hper)

/-- **Zero-area elimination of `Slow` stoppings lacking a competing-gap rival inside `InfiniteReturns`:** -/
public theorem infiniteReturns_no_competing_gap_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (N : ℕ) (A B ε : ℝ), 0 < A ∧ 1 ≤ B ∧ 0 < ε ∧
        ∀ r : ℝ, 0 < r → ∃ n z H, ‖z‖ < r ∧ Slow c z n A B ∧ Stops c z n H ∧
          ∀ G : ↑components,
            (period G + N < period H ∨ (period G = 2 * period H ∧ 2 * period H + N < n)) →
            ε * dist c (central H).val ≤ dist (central G).val (central H).val} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, N, A, B, ε, hA, hB, hε, hno⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨r, hr, hcg⟩ := Ramified.competing_gap hinf hna hA hB hε N
  obtain ⟨n, z, H, hlt, hslow, hstop, hfar⟩ := hno r hr
  obtain ⟨G, hgap, hnear⟩ := hcg hlt hslow hstop
  exact hnear.not_ge (hfar G hgap)

/-- **Simultaneous finite-set avoidance and competing-gap rival forcing on `InfiniteReturns ∩ coreExceptional`:** -/
public theorem coreExceptional_two_avoid_finite_and_competing_gap {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    {T : Set ↑components} (hT : T.Finite) (N : ℕ)
    {A B ε : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z H}, ‖z‖ < δ → Slow c z n A B → Stops c z n H →
      H ∉ T ∧
      (∃ G : ↑components, G ∉ T ∧ Different H G n ∧
        dist (central G).val (central H).val < ε * dist c (central H).val) ∧
      (∃ G' : ↑components,
        (period G' + N < period H ∨ (period G' = 2 * period H ∧ 2 * period H + N < n)) ∧
        dist (central G').val (central H).val < ε * dist c (central H).val) := by
  obtain ⟨δ₁, hδ₁, htwo⟩ := Ramified.two hinf hc.2.2.2.2.2.2 hA hB hε hT
  obtain ⟨δ₂, hδ₂, hcg⟩ := Ramified.competing_gap hinf hc.2.2.2.2.2.2 hA hB hε N
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun hlt hslow hstop ↦ ?_⟩
  obtain ⟨hHT, hG⟩ := htwo (hlt.trans_le (min_le_left _ _)) hslow hstop
  exact ⟨hHT, hG, hcg (hlt.trans_le (min_le_right _ _)) hslow hstop⟩

/-- **Zero-area elimination of uncrowded `Slow` pullbacks inside `InfiniteReturns`:** -/
public theorem infiniteReturns_uncrowded_slow_pull_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧
        ∃ᶠ n : ℕ in atTop, ∃ z : ℂ, Slow c z n A B ∧ ∃ R : ℝ, 0 < R ∧
          (¬ ∃ f, Pull c R n f ∧ f c = z) ∧ ¬ Compete c n (65 * R)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, B, hA, hB, hfreq⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  have hev := Ramified.crowded hinf.exceptional_mem.2 hna hA hB
  obtain ⟨n, ⟨z, hslow, R, hR, hnopull, hnoc⟩, hcrowd⟩ := (hfreq.and_eventually hev).exists
  exact hnoc (hcrowd z hslow R hR hnopull)

/-- **Forced `Slow` crowding (`Pull ∨ Compete`) on `coreExceptional` and universal `Free` score bound on `InfiniteReturns`:** -/
public theorem coreExceptional_slow_crowding_and_local_score_bound
    {A B ε : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) :
    (∀ {c : ℂ}, Renorm.InfiniteReturns c → c ∈ coreExceptional →
      ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, Slow c z n A B → ∀ R : ℝ, 0 < R →
        (∃ f, Pull c R n f ∧ f c = z) ∨ Compete c n (65 * R)) ∧
    (∃ W : ℝ, 0 < W ∧ ∀ {c z : ℂ} {n : ℕ} {H : ↑components},
      Renorm.InfiniteReturns c → Slow c z n A B → Stops c z n H →
      Free H n (ε * dist c (central H).val) → score c H ≤ W) := by
  refine ⟨fun {c} hinf hc ↦ ?_, Ramified.local_score_bound hA hB hε⟩
  filter_upwards [Ramified.crowded hinf.exceptional_mem.2 hc.2.2.2.2.2.2 hA hB] with n hn z hslow R hR
  by_cases hpull : ∃ f, Pull c R n f ∧ f c = z
  · exact Or.inl hpull
  · exact Or.inr (hn z hslow R hR hpull)

end
end MandelbrotArea.Periods.QuadTransferRamifiedRivalsCrowdingBridge
