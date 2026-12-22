module

public import MandelbrotArea.QuadTransferRamifiedRivalsCrowdingBridge

/-!
# Pass 87: High-Period `Meets`, `Slow ∧ Contact`, and `66 * reach` Crowding Eliminations + Thick/Doubling Bounds

Bridges prebuilt `RamifiedCoverage`, `RamifiedCriterion`, `RamifiedReach`, `RamifiedThick`,
and `RamifiedOneDouble` directly onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_high_period_meets_null`: zero-area elimination inside `InfiniteReturns`
   of parameters satisfying `∀ N, ∃ H, N ≤ period H ∧ Meets c H A B`.
2. `coreExceptional_meets_period_bounded_and_score_bound`: on every `InfiniteReturns c` in
   `coreExceptional`, `Meets c H A B` is restricted to bounded periods (`∃ N, ∀ H, Meets c H A B →
   period H < N`), alongside the universal uniform score bound `score c H ≤ L`.
3. `infiniteReturns_slow_contact_frequently_null`: zero-area elimination inside
   `InfiniteReturns` of parameters admitting infinitely many `Slow c z n A B ∧ Contact c z n`.
4. `infiniteReturns_reach_uncompeted_slow_null`: zero-area elimination inside
   `InfiniteReturns` of parameters admitting infinitely many `Slow c z n A B` with
   `¬ Compete c n (66 * reach c z n)`.
5. `coreExceptional_reach_crowding_and_no_slow_contact`: on every `InfiniteReturns c` in
   `coreExceptional`, eventually in `n → ∞`, every `Slow c z n A B` obeys both
   `Compete c n (66 * reach c z n)` and `¬ Contact c z n`.
6. `infiniteReturns_thick_patch_short_score_and_single_double`: packages universal
   `short_bound` (`n ≤ 2 * period H` clear-stopping score bound), universal `force_patch`
   (large Jacobian clear stopping forces a thick `Patch`), and `single_double` (large
   `centerDerivative` on a `Marked.Based` disk forces a period-doubled component).
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferRamifiedReachCoverageCriterionBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Schottky

/-- **Zero-area elimination of arbitrarily high-period `Meets` inside `InfiniteReturns`:** -/
public theorem infiniteReturns_high_period_meets_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧
        ∀ N : ℕ, ∃ H : ↑components, N ≤ period H ∧ Meets c H A B} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, B, hA, hB, hmeets⟩
  exact ⟨hinf, Ramified.coverage hinf.exceptional_mem.2 hA hB hmeets⟩

/-- **Bounded period ceiling for `Meets` on `coreExceptional` plus universal `meets_score` bound:** -/
public theorem coreExceptional_meets_period_bounded_and_score_bound
    {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B) :
    (∀ {c : ℂ}, Renorm.InfiniteReturns c → c ∈ coreExceptional →
      ∃ N : ℕ, ∀ H : ↑components, Meets c H A B → period H < N) ∧
    (∃ L : ℝ, 0 < L ∧ ∀ {c : ℂ} {H : ↑components},
      Renorm.InfiniteReturns c → Meets c H A B → score c H ≤ L) := by
  obtain ⟨L, hL, hsc⟩ := Ramified.meets_score hA hB
  refine ⟨fun {c} hinf hc ↦ ?_, L, hL, fun hinf hm ↦ hsc hinf.exceptional_mem.2 hm⟩
  by_contra hno
  push Not at hno
  exact hc.2.2.2.2.2.2 (Ramified.coverage hinf.exceptional_mem.2 hA hB fun N ↦
    let ⟨H, hm, hle⟩ := hno N; ⟨H, hle, hm⟩)

/-- **Zero-area elimination of infinitely many `Slow ∧ Contact` landings inside `InfiniteReturns`:** -/
public theorem infiniteReturns_slow_contact_frequently_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧
        ∃ᶠ n : ℕ in atTop, ∃ z : ℂ, Slow c z n A B ∧ Contact c z n} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, B, hA, hB, hfreq⟩
  exact ⟨hinf, Ramified.criterion hinf.exceptional_mem.2 hA hB hfreq⟩

/-- **Zero-area elimination of `Slow` landings without `66 * reach` competition inside `InfiniteReturns`:** -/
public theorem infiniteReturns_reach_uncompeted_slow_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (A B : ℝ), 0 < A ∧ 1 ≤ B ∧
        ∃ᶠ n : ℕ in atTop, ∃ z : ℂ, Slow c z n A B ∧ ¬ Compete c n (66 * reach c z n)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, B, hA, hB, hfreq⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  have hev := Ramified.crowded_disk hinf hna hA hB
  obtain ⟨n, ⟨z, hslow, hnoc⟩, hcd⟩ := (hfreq.and_eventually hev).exists
  exact hnoc (hcd z hslow)

/-- **Eventual `66 * reach` crowding and `¬ Contact` for every `Slow` landing on `coreExceptional`:** -/
public theorem coreExceptional_reach_crowding_and_no_slow_contact {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, Slow c z n A B →
      Compete c n (66 * reach c z n) ∧ ¬ Contact c z n := by
  have hcd := Ramified.crowded_disk hinf hc.2.2.2.2.2.2 hA hB
  have hnc : ∀ᶠ n : ℕ in atTop, ¬ ∃ z : ℂ, Slow c z n A B ∧ Contact c z n := by
    rw [← Filter.not_frequently]
    intro hfreq
    exact hc.2.2.2.2.2.2 (Ramified.criterion hinf.exceptional_mem.2 hA hB hfreq)
  filter_upwards [hcd, hnc] with n hcomp hno z hslow
  exact ⟨hcomp z hslow, fun hcon ↦ hno ⟨z, hslow, hcon⟩⟩

/-- **Universal `Thick` short-stopping score bound, forced thick `Patch`, and `OneDouble` period-doubling:** -/
public theorem infiniteReturns_thick_patch_short_score_and_single_double :
    (∀ {A B δ : ℝ}, 0 < A → 1 ≤ B → 0 < δ →
      ∃ W : ℝ, 0 < W ∧ ∀ {c z : ℂ} {n : ℕ} {H : ↑components},
        Renorm.InfiniteReturns c → Slow c z n A B → Stops c z n H → n ≤ 2 * period H →
        clear (central H).val (δ * dist c (central H).val) (period H - 1) → score c H ≤ W) ∧
    (∀ {A B K δ : ℝ}, 0 < A → 1 ≤ B → 1 ≤ K → 0 < δ → δ ≤ 1 / 2 →
      ∃ W L : ℝ, 0 < W ∧ 1 ≤ L ∧ ∀ {c z : ℂ} {n : ℕ} {H : ↑components},
        Renorm.InfiniteReturns c → Slow c z n A B → Stops c z n H →
        clear (central H).val (δ * dist c (central H).val) (period H - 1) →
        W < dist c (central H).val * jac H →
        ∃ x q b f, n = q + 1 + b ∧ period H = q + 1 ∧
          dist c (central H).val = L * dist x (central H).val ∧
          Patch (central H).val x q b (δ * dist c (central H).val) K f) ∧
    (∀ {a : ℂ} {R : ℝ} {q : ℕ} {f : ℂ → ℂ}, Marked.Based a R q f →
      singleCost ≤ R * ‖centerDerivative a q‖ →
      ∃ H : ↑components, period H = 2 * (q + 1) ∧ (central H).val ∈ ball a R ∧
        critical (q + 1) (central H).val = f (central H).val) :=
  ⟨fun hA hB hδ ↦ Ramified.short_bound hA hB hδ,
   fun hA hB hK hδ hu ↦ Ramified.force_patch hA hB hK hδ hu,
   fun hs ht ↦ Ramified.single_double hs ht⟩

end
end MandelbrotArea.Periods.QuadTransferRamifiedReachCoverageCriterionBridge
