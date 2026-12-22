module

public import MandelbrotArea.QuadTransferLandingRealRateRemoveBridge
public import MandelbrotArea.MarkedCollision
public import MandelbrotArea.MarkedGap

/-!
# Pass 97: Controlled/Logarithmic Span-Desynchronization Nullity, Cubic-Power Rate Nullity, `LandingProximity`, and `Marked` Gap Bounds

Bridges prebuilt `SpanSynchronization`, `LandingPower`, `LandingProximity`, `MarkedCollision`,
`MarkedControl`, and `MarkedGap` onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_controlled_span_desynchronized_null`: zero-area elimination inside
   `InfiniteReturns` of parameters admitting arbitrarily deep `Control c j u` precritical
   landings whose stopping radius jumps at some `i ≤ j + 1`.
2. `infiniteReturns_logarithmic_span_desynchronized_null`: zero-area elimination inside
   `InfiniteReturns` of parameters admitting arbitrarily deep logarithmic-scale precritical
   landings whose stopping radius jumps at some `i ≤ j + 1`.
3. `coreExceptional_controlled_and_logarithmic_span_lock`: packages both `SpanSynchronization.synchronize`
   and `SpanSynchronization.logarithmic` radius locks on `InfiniteReturns ∩ coreExceptional`.
4. `infiniteReturns_cubic_power_rate_unsynchronized_null`: zero-area elimination inside
   `InfiniteReturns` of unsynchronized parameters where `((q : ℝ) + 1) ^ 3 * size c q ^ p * ‖dyn c q‖`
   gets arbitrarily small along bounded-derivative returns `‖dyn c q‖ ≤ K`.
5. `landing_proximity_flat_and_near_post`: packages `LandingProximity.near_post`, `Flat.bounded`,
   and `Flat.near` on `InfiniteReturns`.
6. `marked_control_collision_and_quadratic_gap`: packages `MarkedControl.control`,
   `MarkedControl.unique`, `MarkedCollision.encounter`, and `MarkedGap.gap_of_clear`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferSpanMarkedControlGapBridge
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
open MandelbrotArea.Periods.Ramified.Span
open MandelbrotArea.Schottky
open MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Segment.Records

/-- **Zero-area elimination of controlled-span desynchronized landings inside `InfiniteReturns`:** -/
public theorem infiniteReturns_controlled_span_desynchronized_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (A ε : ℝ), 0 < A ∧ 0 < ε ∧
        ∀ (k : ℕ), 8 ≤ k → ∀ b : ℝ, 0 < b →
          ∃ (n j i : ℕ) (z : ℂ) (u : ℝ), j + 1 < n ∧ i ≤ j + 1 ∧
            (quad c)^[n] z = 0 ∧ ‖z‖ < b ∧ ‖mulAt c z n‖ ≤ A ∧
            Control c j u ∧ ‖z‖ ≤ u ^ (4 * k) ∧ 2 * reach c z n ≤ u ^ (2 * (k + 2)) ∧
            (1 + ε) * reach c z n < Ramified.radius c z n i} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, ε, hA, hε, hjump⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨k, hk, b, hb, hsyn⟩ := Span.synchronize hinf hna hA hε
  obtain ⟨n, j, i, z, u, hjn, hij, hz, hlt, hmul, hctrl, hzu, hru, hgt⟩ := hjump k hk b hb
  exact hgt.not_ge (hsyn hjn hz hlt hmul hctrl hzu hru i hij)

/-- **Zero-area elimination of logarithmic-span desynchronized landings inside `InfiniteReturns`:** -/
public theorem infiniteReturns_logarithmic_span_desynchronized_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (A ε : ℝ), 0 < A ∧ 0 < ε ∧
        ∀ (k : ℕ), 8 ≤ k → ∀ b : ℝ, 0 < b →
          ∃ (n j i : ℕ) (z : ℂ), j + 1 < n ∧ i ≤ j + 1 ∧
            (quad c)^[n] z = 0 ∧ ‖z‖ < b ∧ ‖mulAt c z n‖ ≤ A ∧
            ‖z‖ * (16 * 8 ^ j) ^ (4 * k) ≤ 1 ∧
            2 * reach c z n * (16 * 8 ^ j) ^ (2 * (k + 2)) ≤ 1 ∧
            (1 + ε) * reach c z n < Ramified.radius c z n i} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, ε, hA, hε, hjump⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨k, hk, b, hb, hlog⟩ := Span.logarithmic hinf hna hA hε
  obtain ⟨n, j, i, z, hjn, hij, hz, hlt, hmul, hzu, hru, hgt⟩ := hjump k hk b hb
  exact hgt.not_ge (hlog hjn hz hlt hmul hzu hru i hij)

/-- **Controlled and logarithmic span radius locks on `InfiniteReturns ∩ coreExceptional`:** -/
public theorem coreExceptional_controlled_and_logarithmic_span_lock {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    (∃ k : ℕ, 8 ≤ k ∧ ∃ b : ℝ, 0 < b ∧ ∀ {n j : ℕ} {z : ℂ} {u : ℝ},
      j + 1 < n → (quad c)^[n] z = 0 → ‖z‖ < b → ‖mulAt c z n‖ ≤ A →
      Control c j u → ‖z‖ ≤ u ^ (4 * k) → 2 * reach c z n ≤ u ^ (2 * (k + 2)) →
      ∀ i ≤ j + 1, Ramified.radius c z n i ≤ (1 + ε) * reach c z n) ∧
    (∃ k : ℕ, 8 ≤ k ∧ ∃ b : ℝ, 0 < b ∧ ∀ {n j : ℕ} {z : ℂ},
      j + 1 < n → (quad c)^[n] z = 0 → ‖z‖ < b → ‖mulAt c z n‖ ≤ A →
      ‖z‖ * (16 * 8 ^ j) ^ (4 * k) ≤ 1 → 2 * reach c z n * (16 * 8 ^ j) ^ (2 * (k + 2)) ≤ 1 →
      ∀ i ≤ j + 1, Ramified.radius c z n i ≤ (1 + ε) * reach c z n) :=
  ⟨Span.synchronize hinf hc.2.2.2.2.2.2 hA hε,
   Span.logarithmic hinf hc.2.2.2.2.2.2 hA hε⟩

/-- **Zero-area elimination of unsynchronized `InfiniteReturns` parameters with arbitrarily small cubic-power return products:** -/
public theorem infiniteReturns_cubic_power_rate_unsynchronized_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      (∃ (K : ℝ) (p : ℕ), ∀ C : ℝ, 0 < C →
        ∃ q : ℕ, 0 < q ∧ ‖dyn c q‖ ≤ K ∧ ((q : ℝ) + 1) ^ 3 * size c q ^ p * ‖dyn c q‖ < C) ∧
      ∀ A : ℝ, 0 < A → ¬ Synchronized c A} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, ⟨K, p, hsmall⟩, huns⟩
  have hsup : ∃ B : ℝ, 0 < B ∧ Supply c B := by
    by_contra hnosup
    obtain ⟨C, hC, hpow⟩ := Landing.power hinf hnosup K p
    obtain ⟨q, hq, hdyn, hlt⟩ := hsmall C hC
    exact hlt.not_ge (hpow q hq hdyn)
  exact ⟨hinf, Landing.criterion hinf hsup huns⟩

/-- **`LandingProximity` postcritical proximity (`near_post`) and `Flat` orbit bounds (`bounded`, `near`):** -/
public theorem landing_proximity_flat_and_near_post :
    (∀ {c x y : ℂ} {n : ℕ}, ‖x‖ ≤ 2 → 0 < n → (quad c)^[n] x = y → 0 < ‖mulAt c x n‖ →
      ∃ i < n, dist (critical i c) y < 9 * ‖mulAt c x n‖) ∧
    (∀ {c : ℂ} (a : Landing.Flat c), Renorm.InfiniteReturns c →
      (∀ j : ℤ, ‖a.mark j‖ ≤ 2) ∧
      (∀ (j : ℤ) {n : ℕ}, 0 < n → ∃ i < n, dist (critical i c) (a.mark (j + 1)) * a.weight j < 9 * a.weight (j - n))) :=
  ⟨fun hb hm hs hd ↦ Landing.near_post hb hm hs hd,
   fun a hinf ↦ ⟨fun j ↦ a.bounded hinf j, fun j {_} hn ↦ a.near hinf j hn⟩⟩

/-- **`Marked` window control, fixed-point uniqueness, collision phase lower bound, and quadratic gap ceiling:** -/
public theorem marked_control_collision_and_quadratic_gap :
    (∀ {a x : ℂ} {R : ℝ} {n i : ℕ} {g : ℂ → ℂ}, Marked.Based a R n g →
      x ∈ ball a (Marked.windowRadius R) → i < n → 8 * dist x (g x) < dist (g x) (Marked.post g i x)) ∧
    (∀ {a x : ℂ} {R : ℝ} {n : ℕ} {g : ℂ → ℂ}, Marked.Based a R n g →
      x ∈ ball a (Marked.windowRadius R) → g x = x → a = x) ∧
    (∀ {a x : ℂ} {R D : ℝ} {n i : ℕ} {g : ℂ → ℂ}, Marked.Based a R n g →
      D ≤ Marked.windowRadius R → 10 ^ 120 * dist x a < D → x ≠ a → i ≤ n → critical i x = 0 →
      D ≤ 10 ^ 120 * dist x a * phaseValue x n (g x)) ∧
    (∀ {a : ℂ} {R : ℝ} {n i : ℕ}, 0 < R → R ≤ 1 → critical n a = 0 → clear a R n → i < n →
      R * ‖centerDerivative a n‖ ≤ (10 ^ 229) ^ 4 * (‖critical i a‖ * ‖dyn a n‖) ^ 2) :=
  ⟨fun h hm hl ↦ Marked.Based.control h hm hl,
   fun h hm hw ↦ Marked.Based.unique h hm hw,
   fun h hv hd hb hl he ↦ Marked.encounter h hv hd hb hl he,
   fun hp hv he hb hl ↦ Marked.gap_of_clear hp hv he hb hl⟩

end
end MandelbrotArea.Periods.QuadTransferSpanMarkedControlGapBridge
