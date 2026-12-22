module

public import MandelbrotArea.QuadTransferRamifiedLatePeersSurplusBridge
public import MandelbrotArea.RamifiedIsolated
public import MandelbrotArea.RamifiedSamples
public import MandelbrotArea.RamifiedPartialDelay

/-!
# Pass 90: Guarded-Paired Sample Nullity, Isolated Short-vs-Double Dichotomy, and `PartialDelay` Bounds

Bridges prebuilt `RamifiedSamples`, `RamifiedIsolated`, `RamifiedNear`, `RamifiedPartialDelay`,
and `RamifiedSingle` onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_guarded_paired_contact_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting infinitely many `Guarded c i κ β` paired samples with `η ≤ ‖dyn c (i + 1)‖`
   and `Contact c (g 0) (i + 1)`.
2. `infiniteReturns_guarded_paired_uncompeted_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting infinitely many `Guarded c i κ β` paired samples with `η ≤ ‖dyn c (i + 1)‖`
   and `¬ Compete c (i + 1) (66 * reach c (g 0) (i + 1))`.
3. `coreExceptional_guarded_paired_crowding_and_no_contact`: on every `InfiniteReturns c` in
   `coreExceptional`, eventually every `Guarded` paired sample with `η ≤ ‖dyn c (i + 1)‖` obeys
   both `Compete c (i + 1) (66 * reach c (g 0) (i + 1))` and `¬ Contact c (g 0) (i + 1)`.
4. `infiniteReturns_isolated_short_or_double_bound`: exact dichotomy on `Only c n R H` stoppings
   (`dist c (central H) ≤ 2`, plus either a `Single` pullback for `n < 2 * period H` or the
   Jacobian bound `(R - dist c (central H)) * jac H ≤ Double.cost` for `2 * period H ≤ n`).
5. `ramified_samples_clearance_and_guarded_slow`: packages `RamifiedSamples.clearance` and
   quantitative `RamifiedSamples.guarded_slow`.
6. `ramified_partial_delay_and_small_scale`: packages universal `RamifiedPartialDelay.partial_delay`,
   `RamifiedNear.Stops.branch`, and `RamifiedNear.small_scale`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferRamifiedSamplesIsolatedDelayBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Schottky

/-- **Zero-area elimination of `Guarded` paired samples realizing `Contact` inside `InfiniteReturns`:** -/
public theorem infiniteReturns_guarded_paired_contact_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (κ β ε η K : ℝ), 0 < κ ∧ 0 < β ∧ 0 < ε ∧ 0 < η ∧
        ∃ᶠ i : ℕ in atTop, Guarded c i κ β ∧ η ≤ ‖dyn c (i + 1)‖ ∧
          ∃ g, Paired c i ε K g ∧ Contact c (g 0) (i + 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, κ, β, ε, η, K, hκ, hβ, hε, hη, hfreq⟩
  obtain ⟨A, B, hA, hB, hsamp⟩ := Ramified.sample_slow hκ hβ hε hη K
  refine ⟨hinf, Ramified.criterion hinf.exceptional_mem.2 hA hB ?_⟩
  rw [Filter.frequently_atTop] at hfreq ⊢
  intro N
  obtain ⟨i, hi, hg, hdyn, g, hpair, hcon⟩ := hfreq N
  exact ⟨i + 1, by omega, g 0, hsamp hinf hg hpair hdyn, hcon⟩

/-- **Zero-area elimination of `Guarded` paired samples lacking `66 * reach` competition inside `InfiniteReturns`:** -/
public theorem infiniteReturns_guarded_paired_uncompeted_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (κ β ε η K : ℝ), 0 < κ ∧ 0 < β ∧ 0 < ε ∧ 0 < η ∧
        ∃ᶠ i : ℕ in atTop, Guarded c i κ β ∧ η ≤ ‖dyn c (i + 1)‖ ∧
          ∃ g, Paired c i ε K g ∧ ¬ Compete c (i + 1) (66 * reach c (g 0) (i + 1))} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, κ, β, ε, η, K, hκ, hβ, hε, hη, hfreq⟩
  obtain ⟨A, B, hA, hB, hsamp⟩ := Ramified.sample_slow hκ hβ hε hη K
  refine ⟨hinf, ?_⟩
  by_contra hna
  have hev := Ramified.crowded_disk hinf hna hA hB
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨i, hi, hg, hdyn, g, hpair, hnoc⟩ := hfreq N
  exact hnoc (hN (i + 1) (by omega) (g 0) (hsamp hinf hg hpair hdyn))

/-- **Eventual `66 * reach` crowding and `¬ Contact` for all `Guarded` paired samples on `coreExceptional`:** -/
public theorem coreExceptional_guarded_paired_crowding_and_no_contact {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    {κ β ε η : ℝ} (hκ : 0 < κ) (hβ : 0 < β) (hε : 0 < ε) (hη : 0 < η) (K : ℝ) :
    ∀ᶠ i : ℕ in atTop, Guarded c i κ β → η ≤ ‖dyn c (i + 1)‖ →
      ∀ g, Paired c i ε K g →
        Compete c (i + 1) (66 * reach c (g 0) (i + 1)) ∧ ¬ Contact c (g 0) (i + 1) := by
  obtain ⟨A, B, hA, hB, hsamp⟩ := Ramified.sample_slow hκ hβ hε hη K
  have hev :=
    QuadTransferRamifiedReachCoverageCriterionBridge.coreExceptional_reach_crowding_and_no_slow_contact
      hinf hc hA hB
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun i hi hg hdyn g hpair ↦ hN (i + 1) (by omega) (g 0) (hsamp hinf hg hpair hdyn)⟩

/-- **Exact isolated-stopping dichotomy (`n < 2 * period H` pullback vs `2 * period H ≤ n` Jacobian bound):** -/
public theorem infiniteReturns_isolated_short_or_double_bound {c z : ℂ} {n : ℕ}
    {H : ↑components} {R : ℝ}
    (hinf : Renorm.InfiniteReturns c) (hstop : Stops c z n H) (hz : (quad c)^[n] z = 0)
    (hreach : reach c z n < R) (honly : Only c n R H) :
    dist c (central H).val ≤ 2 ∧
      ((n < 2 * period H ∧
          ∀ {r : ℝ}, dist c (central H).val + r ≤ R →
            ∃ (F : ℂ → ℂ) (q b : ℕ), q + 1 + b = n ∧ period H = q + 1 ∧
              Pull c R q F ∧ Single (central H) r q b F ∧ F c = (quad c)^[b + 1] z) ∨
        (2 * period H ≤ n ∧
          (dist c (central H).val < R →
            (R - dist c (central H).val) * jac H ≤ Double.cost))) := by
  refine ⟨hstop.small hinf hz, ?_⟩
  rcases lt_or_ge n (2 * period H) with hlt | hge
  · exact Or.inl ⟨hlt, fun hr ↦ Ramified.isolated hinf hstop hz hlt hreach honly hr⟩
  · exact Or.inr ⟨hge, fun hd ↦ Ramified.double hge honly hd⟩

/-- **Quadratic orbit clearance and quantitative `Slow` parameters for `Guarded` paired samples:** -/
public theorem ramified_samples_clearance_and_guarded_slow :
    (∀ {c z : ℂ} {i j : ℕ} {κ β : ℝ},
      Guarded c i κ β → (quad c)^[i + 1] z = 0 → j < i + 1 →
      mass c i κ β * ‖critical i c‖ ^ 2 ≤ ‖(quad c)^[j] z‖ ^ 2) ∧
    (∀ {c : ℂ} {i : ℕ} {κ β ε K A B : ℝ} {g : ℂ → ℂ},
      Renorm.InfiniteReturns c → Guarded c i κ β → Paired c i ε K g →
      twinSize c i (g 0) ≤ A → B ≤ mass c i κ β → 0 < B →
      Slow c (g 0) (i + 1) (√A) (√(A / B))) :=
  ⟨fun hs he hl ↦ Ramified.clearance hs he hl,
   fun hs ht hv hl hy hb ↦ Ramified.guarded_slow hs ht hv hl hy hb⟩

/-- **Universal `partial_delay`, `Stops.branch`, and `small_scale` bounds:** -/
public theorem ramified_partial_delay_and_small_scale :
    (∃ L : ℝ, 1 ≤ L ∧ ∀ {a x c : ℂ} {m q b N : ℕ} {R T η K : ℝ} {f},
      Marked.Based a R q f → 0 < dist x a → 3 * dist x a ≤ R / 2 →
      4 * dist x a ≤ Marked.windowRadius (R / 2) →
      Initial c N η → dist a c < η → R ≤ η → 0 < m → m ≤ q → q ≤ m + N →
      ‖a‖ ≤ 2 → T ≤ 1 → 16 * R ≤ η * T → clear a T m →
      L ≤ K → 4 * (256 * L + 2) ≤ η * K →
      (∀ y ∈ ball x (dist x a / 8), ∃ w, f y = quad y w ∧ Rapid y w m q b K) →
      m + N + 1 < b) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ L : ℝ, 1 ≤ L ∧ ∀ a c d : ℂ, Segment c a d L →
      64 * ‖d‖ ≤ Marked.windowRadius (ε * dist c a)) :=
  ⟨Ramified.partial_delay, fun hε ↦ Ramified.small_scale hε⟩

end
end MandelbrotArea.Periods.QuadTransferRamifiedSamplesIsolatedDelayBridge
