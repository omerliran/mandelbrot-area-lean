module

public import MandelbrotArea.QuadTransferTwinCoverageGuardedReturnsBridge
public import MandelbrotArea.LandingCases
public import MandelbrotArea.LandingCrowding

/-!
# Pass 93: `LandingCases` Nullity, `Previous` Bounded-Ratio Eliminations, `Slow`/`Both` Obstructions, and Superpolynomial `Landing.Flat` Crowding

Bridges prebuilt `LandingCases`, `LandingBridge`, `LandingFailure`, and `LandingCrowding`
directly onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_non_sparse_unsynchronized_null`: zero-area elimination inside
   `InfiniteReturns` of parameters satisfying `¬ Sparse c ∧ ∀ A > 0, ¬ Synchronized c A`
   (and symmetrically `(∃ A > 0, Supply c A) ∧ ∀ A > 0, ¬ Synchronized c A`).
2. `infiniteReturns_previous_bounded_ratio_unsynchronized_null`: zero-area elimination
   inside `InfiniteReturns` of parameters admitting arbitrarily small `Previous c k q (2 * size c q)`
   passages with bounded ratio `‖dyn c q‖ ≤ K * ‖dyn c k‖` while failing `Synchronized c A` for all `A > 0`.
3. `infiniteReturns_slow_without_both_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting arbitrarily small `Slow c z n A 12` landings (`0 < n`) with `¬ Both c z n N ε`.
4. `coreExceptional_sparse_or_synchronized_and_both`: on every `InfiniteReturns c` in
   `coreExceptional`, `Sparse c ∨ ∃ A > 0, Synchronized c A`, `(¬ ∃ B > 0, Supply c B) → Sparse c`,
   `∀ A > 0, Supply c A → Synchronized c A`, and small `Slow c z n A 12` landings force `Both c z n N ε`.
5. `infiniteReturns_landing_bridge_previous_slow`: unconditional `Previous c k q (2 * size c q)`
   and `Slow c z (q - k) (24 * 10 ^ 60 * (‖dyn c q‖ / ‖dyn c k‖)) 12` landing for every `0 < q`.
6. `infiniteReturns_landing_flat_superpolynomial_crowding`: superpolynomial crowding
   `Crowded c q U (a.mark (j + 1)) (C * R ^ p)` and `Crowded c q U (a.mark (j + 1)) (ε * R ^ p)`
   for any `Landing.Flat c`, plus `peak_location`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferLandingCasesCrowdingBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Schottky

/-- **Zero-area elimination of non-`Sparse` (and `Supply`-bearing) unsynchronized parameters inside `InfiniteReturns`:** -/
public theorem infiniteReturns_non_sparse_unsynchronized_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ ¬ Landing.Sparse c ∧
      ∀ A : ℝ, 0 < A → ¬ Synchronized c A} = 0 ∧
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ (∃ A : ℝ, 0 < A ∧ Supply c A) ∧
      ∀ A : ℝ, 0 < A → ¬ Synchronized c A} = 0 := by
  refine ⟨measure_mono_null ?_ infiniteReturns_ample_null,
    measure_mono_null ?_ infiniteReturns_ample_null⟩
  · rintro c ⟨hinf, hns, huns⟩
    exact ⟨hinf, Landing.coverage hinf hns huns⟩
  · rintro c ⟨hinf, hsup, huns⟩
    exact ⟨hinf, Landing.criterion hinf hsup huns⟩

/-- **Zero-area elimination of unsynchronized parameters with arbitrarily small bounded-ratio `Previous` passages:** -/
public theorem infiniteReturns_previous_bounded_ratio_unsynchronized_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      (∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ →
        ∃ k q, Previous c k q (2 * size c q) ∧ size c q < δ ∧ ‖dyn c q‖ ≤ K * ‖dyn c k‖) ∧
      ∀ A : ℝ, 0 < A → ¬ Synchronized c A} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, ⟨K, hK, hprev⟩, huns⟩
  have hsup : Supply c (24 * 10 ^ 60 * K) := Landing.supply hinf K hprev
  exact ⟨hinf, Landing.criterion hinf ⟨24 * 10 ^ 60 * K, by positivity, hsup⟩ huns⟩

/-- **Zero-area elimination of arbitrarily small `Slow c z n A 12` landings lacking `Both c z n N ε`:** -/
public theorem infiniteReturns_slow_without_both_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (N : ℕ) (A ε : ℝ), 0 < A ∧ 0 < ε ∧
        ∀ δ : ℝ, 0 < δ → ∃ n z, 0 < n ∧ ‖z‖ < δ ∧ Slow c z n A 12 ∧ ¬ Both c z n N ε} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, N, A, ε, hA, hε, hno⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨δ, hδ, htog⟩ := Landing.together hinf hna hA N hε
  obtain ⟨n, z, hn, hlt, hslow, hnb⟩ := hno δ hδ
  exact hnb (htog hn hlt hslow)

/-- **`LandingCases` / `LandingFailure` structural reductions on `InfiniteReturns ∩ coreExceptional`:** -/
public theorem coreExceptional_sparse_or_synchronized_and_both {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional) :
    (Landing.Sparse c ∨ ∃ A : ℝ, 0 < A ∧ Synchronized c A) ∧
    ((¬ ∃ B : ℝ, 0 < B ∧ Supply c B) → Landing.Sparse c) ∧
    (∀ {A : ℝ}, 0 < A → Supply c A → Synchronized c A) ∧
    (∀ {A ε : ℝ} (N : ℕ), 0 < A → 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z : ℂ}, 0 < n → ‖z‖ < δ → Slow c z n A 12 →
        Both c z n N ε) :=
  ⟨Landing.failure hinf hc.2.2.2.2.2.2,
   fun hno ↦ Landing.sparse hinf hno,
   fun hA hsup ↦ hsup.synchronized hinf hc.2.2.2.2.2.2 hA,
   fun N hA hε ↦ Landing.together hinf hc.2.2.2.2.2.2 hA N hε⟩

/-- **Unconditional `LandingBridge` `Previous` passage and `Slow` landing for every `0 < q`:** -/
public theorem infiniteReturns_landing_bridge_previous_slow {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) {q : ℕ} (hq : 0 < q) :
    ∃ k, Previous c k q (2 * size c q) ∧
      1 ≤ 10 ^ 120 * (‖dyn c q‖ / ‖dyn c k‖) ∧
      ∃ z, ‖z‖ ≤ 6 * 10 ^ 60 * size c q ∧
        Slow c z (q - k) (24 * 10 ^ 60 * (‖dyn c q‖ / ‖dyn c k‖)) 12 :=
  Landing.bridge hinf hq

/-- **Superpolynomial `Landing.Flat` crowding (`crowd`, `rapid`) and `peak_location` on `Renorm.InfiniteReturns`:** -/
public theorem infiniteReturns_landing_flat_superpolynomial_crowding {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (a : Landing.Flat c) :
    (∀ (j : ℤ) (p : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ {q U V R}, Level c q U V → Multiples c q R →
      R < ‖a.mark j‖ → Crowded c q U (a.mark (j + 1)) (C * R ^ p)) ∧
    (∀ (j : ℤ) (p : ℕ) {ε : ℝ}, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {q U V R}, Level c q U V →
      Multiples c q R → R < δ → Crowded c q U (a.mark (j + 1)) (ε * R ^ p)) ∧
    (2 * ‖a.mark 0‖ ≤ 1 ∧ 1 ≤ 2 * ‖a.mark 1‖) :=
  ⟨fun j p ↦ a.crowd hinf j p, fun j p _ hε ↦ a.rapid hinf j p hε, a.peak_location⟩

end
end MandelbrotArea.Periods.QuadTransferLandingCasesCrowdingBridge
