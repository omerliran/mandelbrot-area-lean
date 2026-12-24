module

public import MandelbrotArea.QuadTransferLandingLevelsAnnulusCutoffBridge
public import MandelbrotArea.LandingReal
public import MandelbrotArea.LandingRemove

/-!
# Pass 96: `LandingRate` Nullity, Real-Slice `Supply 32`/`Synchronized 32`, `LandingRemove` Conjugate-Pair Gaps, and `Minima`

Bridges prebuilt `LandingRate`, `LandingReal`, `LandingRemove`, `LandingPassage`, and `LandingSequence`
onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_polynomially_small_return_rate_unsynchronized_null`: zero-area elimination
   inside `InfiniteReturns` of unsynchronized parameters admitting infinitely many `q → ∞` with
   `‖dyn c q‖ ≤ K` and `((q : ℝ) + 1) * size c q ^ p ≤ B`.
2. `coreExceptional_synchronized_or_superpolynomial_return_rate_and_minima`: exact dichotomy on
   `InfiniteReturns ∩ coreExceptional`: either `∃ A > 0, Supply c A ∧ Synchronized c A`, or
   `Nonempty (Landing.Minima c)` and every bounded-derivative return obeys `B < (q + 1) * size c q ^ p`.
3. `coreExceptional_polynomially_small_return_rate_forces_synchronized`: on `InfiniteReturns ∩ coreExceptional`,
   infinitely many returns with `‖dyn c q‖ ≤ K` and `(q + 1) * size c q ^ p ≤ B` force `Supply ∧ Synchronized`.
4. `real_infiniteReturns_supply_32_and_coreExceptional_synchronized_32`: unconditional `Supply (t : ℂ) 32`,
   `on_row` slow landing, `small_rows`, and `Synchronized (t : ℂ) 32` on real `coreExceptional`.
5. `real_coreExceptional_removed_and_conjugate_paired_gap`: on real `InfiniteReturns ∩ coreExceptional`,
   eventual `LandingRemove.removed` and period-doubling non-real conjugate pair `z, conj z` (`paired_gap`).
6. `landing_passage_view_and_minima_asymptotics`: packages `Passage.view` and `Minima` asymptotics.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators ComplexConjugate

namespace MandelbrotArea.Periods.QuadTransferLandingRealRateRemoveBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Schottky
open MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Segment.Records

/-- **Zero-area elimination of unsynchronized `InfiniteReturns` parameters with polynomially small bounded-derivative returns:** -/
public theorem infiniteReturns_polynomially_small_return_rate_unsynchronized_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      (∃ (p : ℕ) (K B : ℝ), ∃ᶠ q : ℕ in atTop, ‖dyn c q‖ ≤ K ∧ ((q : ℝ) + 1) * size c q ^ p ≤ B) ∧
      ∀ A : ℝ, 0 < A → ¬ Synchronized c A} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, ⟨p, K, B, hrate⟩, huns⟩
  exact ⟨hinf, Landing.criterion hinf (Landing.of_rate hinf p K B hrate) huns⟩

/-- **Exact dichotomy on `InfiniteReturns ∩ coreExceptional`: either `Supply ∧ Synchronized`
or `Nonempty (Landing.Minima c)` with superpolynomially slow bounded-derivative returns:** -/
public theorem coreExceptional_synchronized_or_superpolynomial_return_rate_and_minima {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional) :
    (∃ A : ℝ, 0 < A ∧ Supply c A ∧ Synchronized c A) ∨
    (Nonempty (Landing.Minima c) ∧
      ∀ (K B : ℝ) (p : ℕ), ∀ᶠ q : ℕ in atTop, ‖dyn c q‖ ≤ K → B < ((q : ℝ) + 1) * size c q ^ p) := by
  by_cases hsup : ∃ B : ℝ, 0 < B ∧ Supply c B
  · obtain ⟨A, hA, hs⟩ := hsup
    exact Or.inl ⟨A, hA, hs, hs.synchronized hinf hc.2.2.2.2.2.2 hA⟩
  · exact Or.inr ⟨Landing.minima hinf hsup, fun K B p ↦ Landing.rate hinf hsup K B p⟩

/-- **On `InfiniteReturns ∩ coreExceptional`, polynomially small bounded-derivative returns force `Supply ∧ Synchronized`:** -/
public theorem coreExceptional_polynomially_small_return_rate_forces_synchronized {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    (p : ℕ) (K B : ℝ)
    (hrate : ∃ᶠ q : ℕ in atTop, ‖dyn c q‖ ≤ K ∧ ((q : ℝ) + 1) * size c q ^ p ≤ B) :
    ∃ A : ℝ, 0 < A ∧ Supply c A ∧ Synchronized c A := by
  obtain ⟨A, hA, hs⟩ := Landing.of_rate hinf p K B hrate
  exact ⟨A, hA, hs, hs.synchronized hinf hc.2.2.2.2.2.2 hA⟩

/-- **Real-slice unconditional `Supply 32`, `on_row` slow landing, `small_rows`, and `coreExceptional` `Synchronized 32`:** -/
public theorem real_infiniteReturns_supply_32_and_coreExceptional_synchronized_32 {t : ℝ}
    (hinf : Renorm.InfiniteReturns (t : ℂ)) :
    Supply (t : ℂ) 32 ∧
    (∀ {q : ℕ}, Row t q → ∃ u : ℝ, 0 < u ∧ u ≤ |Q t q| ∧
      (∀ j, 0 < j → j < q → |Q t q| < ‖(quad (t : ℂ))^[j] (u : ℂ)‖) ∧
      Shadow t q (quad t u) ∧ Slow (t : ℂ) (u : ℂ) q 32 1) ∧
    (∀ {r : ℝ}, 0 < r → ∀ᶠ q in atTop, Row t q → |Q t q| < r) ∧
    ((t : ℂ) ∈ coreExceptional → Synchronized (t : ℂ) 32) :=
  ⟨Landing.real_supply hinf,
   fun hrow ↦ Landing.on_row hrow,
   fun hr ↦ Landing.small_rows hinf hr,
   fun hc ↦ Landing.real_synchronized hinf hc.2.2.2.2.2.2⟩

/-- **Real-slice `coreExceptional` touch removal and period-doubling complex-conjugate `paired_gap`:** -/
public theorem real_coreExceptional_removed_and_conjugate_paired_gap {t : ℝ}
    (hinf : Renorm.InfiniteReturns (t : ℂ)) (hc : (t : ℂ) ∈ coreExceptional)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    (∀ᶠ q in atTop, ∀ w : Row t q, ∀ R, (1 + ε) * (w.record.root - t) ≤ R →
      ∃ i, j + i < q ∧ ∃ u, Rigidity.Segment.Touch q i t R u) ∧
    (∀ᶠ q in atTop, ∀ w : Row t q, ∀ {p}, ∀ u : Row t p, q = 2 * p →
      ∀ R, (1 + ε) * (w.record.root - t) ≤ R → R ≤ u.record.root - t → R ≤ 2 →
      ∃ i, j + (i + 1) < q ∧ ∃ z, Rigidity.Segment.Touch q i t R z ∧ FirstHit z i ∧
        conj z ≠ z ∧ R ≤ Route.reach * dist z t ∧ Rigidity.Segment.Touch q i t R (conj z)) :=
  ⟨Landing.removed hinf hc.2.2.2.2.2.2 hε j, Landing.paired_gap hinf hc.2.2.2.2.2.2 hε j⟩

/-- **`LandingPassage.view` and `LandingSequence.Minima` asymptotics:** -/
public theorem landing_passage_view_and_minima_asymptotics :
    (∀ {c x : ℂ} {m : ℕ} {R : ℝ}, Passage c x m R → NoShort c m →
      ∃ f g v, View c x m R f g v) ∧
    (∀ {c : ℂ} (m : Landing.Minima c),
      Tendsto m.time atTop atTop ∧
      (∀ j : ℤ, Tendsto (fun i ↦ m.index i j) atTop atTop) ∧
      (∀ j : ℤ, ∀ᶠ i in atTop, m.index i (j + 1) = m.index i j + 1) ∧
      (∀ (i : ℕ) (j : ℤ), m.cell i j ∈ closedBall (0 : ℂ) 2 ×ˢ Icc (0 : ℝ) 1)) :=
  ⟨fun h s ↦ h.view s, fun m ↦ ⟨m.later, fun j ↦ m.late j, fun j ↦ m.next j, fun i j ↦ m.inside i j⟩⟩

end
end MandelbrotArea.Periods.QuadTransferLandingRealRateRemoveBridge
