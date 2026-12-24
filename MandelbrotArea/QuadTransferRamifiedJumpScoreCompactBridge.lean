module

public import MandelbrotArea.QuadTransferRamifiedReachCoverageCriterionBridge
public import MandelbrotArea.RamifiedJumpScore
public import MandelbrotArea.RamifiedCompact
public import MandelbrotArea.RamifiedRatioDrop
public import MandelbrotArea.RamifiedBand

/-!
# Pass 88: First-Step & Fixed-Depth Radius-Jump Nullity, `Compact.shifted` Pullbacks, and `RatioDrop`/`Band` Bounds

Bridges prebuilt `RamifiedJumpScore`, `RamifiedCompact`, `RamifiedJumpNear`, `RamifiedRatioDrop`,
and `RamifiedBand` onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_first_radius_jump_null`: zero-area elimination inside `InfiniteReturns` of
   parameters admitting arbitrarily small bounded-derivative precritical landings (`1 < n`,
   `‖mulAt c z n‖ ≤ A`) with a first-step radius jump `(1 + ε) * reach c z n < radius c z n 1`.
2. `coreExceptional_fixed_depth_radius_lock`: combining `Ramified.first_change` and
   `Ramified.change_test`, on every `InfiniteReturns c` in `coreExceptional` and any fixed
   depth `j : ℕ`, sufficiently small bounded-derivative precritical landings satisfy both
   `radius c z n 1 ≤ (1 + ε) * reach c z n` and `radius c z n j ≤ (1 + ε) * reach c z n`.
3. `infiniteReturns_fixed_depth_radius_jump_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting arbitrarily small bounded-derivative precritical landings with a
   radius jump `(1 + ε) * reach c z n < radius c z n j` at any fixed depth `j : ℕ`.
4. `infiniteReturns_jump_score_comparability_and_bound`: universal comparability and score
   ceiling for first-step radius jumps across all `InfiniteReturns` parameters.
5. `infiniteReturns_compact_shifted_pullback_and_center_deriv_bound`: universal holomorphic
   pullback and `centerDerivative` bound along `Segment c a d L` from `RamifiedCompact.shifted`.
6. `ramified_ratio_schwarz_step_and_band_transport`: packages `ratio_schwarz`, `radius_step`,
   and `Ramified.transport` on `band ⊆ zone`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferRamifiedJumpScoreCompactBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits MandelbrotArea.Periods.Renorm.Visits.Punctures MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Schottky

/-- **Zero-area elimination of bounded-derivative first-step radius jumps inside `InfiniteReturns`:** -/
public theorem infiniteReturns_first_radius_jump_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (A ε : ℝ), 0 < A ∧ 0 < ε ∧
        ∀ r : ℝ, 0 < r → ∃ n z, 1 < n ∧ ‖z‖ < r ∧ (quad c)^[n] z = 0 ∧
          ‖mulAt c z n‖ ≤ A ∧ (1 + ε) * reach c z n < Ramified.radius c z n 1} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, ε, hA, hε, hjump⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨r, hr, hfc⟩ := Ramified.first_change hinf hna hA hε
  obtain ⟨n, z, h1n, hlt, hz, hmul, hgt⟩ := hjump r hr
  exact hgt.not_ge (hfc h1n hlt hz hmul)

/-- **Fixed-depth `j` radius lock on `InfiniteReturns ∩ coreExceptional`**
(combining `Ramified.first_change` with `Ramified.change_test`): -/
public theorem coreExceptional_fixed_depth_radius_lock {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    (j : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} {z : ℂ}, 1 < n → j < n → ‖z‖ < r →
      (quad c)^[n] z = 0 → ‖mulAt c z n‖ ≤ A →
      Ramified.radius c z n 1 ≤ (1 + ε) * reach c z n ∧
      Ramified.radius c z n j ≤ (1 + ε) * reach c z n := by
  obtain ⟨δ, b, hδ, hb, hct⟩ := Ramified.change_test j hε
  obtain ⟨r₁, hr₁, hfc⟩ := Ramified.first_change hinf hc.2.2.2.2.2.2 hA (lt_min hδ hε)
  refine ⟨min r₁ b, lt_min hr₁ hb, fun {n z} h1n hjn hlt hz hmul ↦ ?_⟩
  have h1 := hfc h1n (hlt.trans_le (min_le_left _ _)) hz hmul
  have hrpos : 0 ≤ reach c z n := (Ramified.positive hinf (by omega) hz).le
  have h1ε : Ramified.radius c z n 1 ≤ (1 + ε) * reach c z n :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right δ ε]) hrpos)
  have h1δ : Ramified.radius c z n 1 ≤ (1 + δ) * reach c z n :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ ε]) hrpos)
  exact ⟨h1ε, hct hinf hjn hz (hlt.trans_le (min_le_right _ _)) h1δ⟩

/-- **Zero-area elimination of bounded-derivative radius jumps at any fixed depth `j` inside `InfiniteReturns`:** -/
public theorem infiniteReturns_fixed_depth_radius_jump_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (j : ℕ) (A ε : ℝ), 0 < A ∧ 0 < ε ∧
        ∀ r : ℝ, 0 < r → ∃ n z, 1 < n ∧ j < n ∧ ‖z‖ < r ∧ (quad c)^[n] z = 0 ∧
          ‖mulAt c z n‖ ≤ A ∧ (1 + ε) * reach c z n < Ramified.radius c z n j} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, j, A, ε, hA, hε, hjump⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨δ, b, hδ, hb, hct⟩ := Ramified.change_test j hε
  obtain ⟨r₁, hr₁, hfc⟩ := Ramified.first_change hinf hna hA hδ
  obtain ⟨n, z, h1n, hjn, hlt, hz, hmul, hgt⟩ := hjump (min r₁ b) (lt_min hr₁ hb)
  have h1δ := hfc h1n (hlt.trans_le (min_le_left _ _)) hz hmul
  exact hgt.not_ge (hct hinf hjn hz (hlt.trans_le (min_le_right _ _)) h1δ)

/-- **Universal comparability and score bound on first-step radius jumps (`RamifiedJumpScore.jump_score`):** -/
public theorem infiniteReturns_jump_score_comparability_and_bound
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ W B : ℝ, 0 < W ∧ 1 ≤ B ∧ ∀ {c z : ℂ} {q : ℕ} {H : ↑components},
      Renorm.InfiniteReturns c → 0 < q → (quad c)^[q + 1] z = 0 → Stops c z (q + 1) H →
      (1 + ε) * reach c z (q + 1) < Ramified.radius c z (q + 1) 1 →
      comparable c z (q + 1) B ∧ (‖mulAt c z (q + 1)‖ ≤ A → score c H ≤ W) :=
  Ramified.jump_score hA hε

/-- **Universal shifted holomorphic pullback and `centerDerivative` ceiling (`RamifiedCompact.shifted`):** -/
public theorem infiniteReturns_compact_shifted_pullback_and_center_deriv_bound
    {A B L : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hL : 1 ≤ L) :
    ∃ W : ℝ, 0 < W ∧ ∀ {c a d z : ℂ} {n : ℕ},
      Renorm.InfiniteReturns c → Segment c a d L → 0 < n → Slow c z n A B →
      dist c a ≤ reach c z n →
      ∃ g, Pull c (dist c a - ‖d‖ / 8) n g ∧ g c = z ∧
        a + d ∈ ball c (dist c a - ‖d‖ / 8) ∧
        ∀ {F : ℂ → ℂ} {q b : ℕ}, q + 1 + b = n →
          Single a (64 * ‖d‖) q b F → F (a + d) = (quad (a + d))^[b + 1] (g (a + d)) →
          dist c a * ‖centerDerivative a q‖ ≤ W :=
  Ramified.shifted hA hB hL

/-- **Universal `ratio_schwarz`, `radius_step` shift identity, and `Ramified.transport` on `band`:** -/
public theorem ramified_ratio_schwarz_step_and_band_transport :
    (∀ {a x : ℂ} {R : ℝ} {q i : ℕ} {f g : ℂ → ℂ},
      Marked.Based a R q f → Pull a R i g → (∀ y ∈ ball a R, g y ≠ y) →
      x ∈ ball a (Marked.windowRadius R / 2) →
      Marked.windowRadius R * dist x (f x) ≤ 2 * (toll 2 + 1) * dist x a * dist (g x) x) ∧
    (∀ (c z : ℂ) (n j : ℕ),
      Ramified.radius c z n (j + 1) = Ramified.radius c ((quad c)^[j] z) (n - j) 1) ∧
    (∀ {B : ℝ}, 1 ≤ B → ∃ K : ℝ, 1 ≤ K ∧ ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f zone →
      (∀ z ∈ zone, f z ≠ 0) → (∀ z ∈ zone, f z ≠ 1) →
      1 ≤ B * ‖f 1‖ → ∀ u ∈ band, 1 ≤ K * ‖f u‖) :=
  ⟨fun hs ht hu hv ↦ Ramified.ratio_schwarz hs ht hu hv,
   fun c z n j ↦ Ramified.radius_step c z n j,
   fun hB ↦ Ramified.transport hB⟩

end
end MandelbrotArea.Periods.QuadTransferRamifiedJumpScoreCompactBridge
