module

public import MandelbrotArea.QuadTransferSatellitesSummableHighPeriodsBridge
public import MandelbrotArea.RealCoverage
public import MandelbrotArea.RealRenormalization
public import MandelbrotArea.SurgeryBlocksBounded

/-!
# Pass 79: Real-Slice Coverage Obstructions, Surgery-Blocks Bounded-Contact Nullity, and Period-Doubling Disjointness

Bridges prebuilt `RealCoverage`, `SurgeryBlocksBounded`, and `RealRenormalization`
directly into `Renorm.InfiniteReturns` and `coreExceptional`:

1. `coreExceptional_real_not_frequently_pass_or_gap`: no real parameter
   `(c : ℂ) ∈ coreExceptional` can satisfy `HasLevel (c : ℂ) q ∧ (Return.Pass ∨ Gap)`
   frequently along `q → ∞`.
2. `coreExceptional_real_eventually_no_pass_and_no_gap`: for every real
   `(c : ℂ) ∈ coreExceptional`, eventually for all large `q` with `HasLevel (c : ℂ) q`,
   both `¬Return.Pass (c : ℂ) (q - 1)` and `¬RealBounds.Gap c q` hold.
3. `real_frequently_pass_or_gap_infinite_ample_and_score`: any real parameter
   satisfying `∃ᶠ q, HasLevel (c : ℂ) q ∧ (Return.Pass (c : ℂ) (q - 1) ∨ Gap c q)`
   lies in `InfiniteReturns ∩ exceptional ∩ Ample` and admits period-`q` hyperbolic
   components with `score (c : ℂ) U ≤ 16512 ^ 2` at every such `q`.
4. `infiniteReturns_surgery_blocks_bounded_contacts_null`: zero-area elimination
   inside `InfiniteReturns` of all parameters satisfying `Surgery.Blocks.bounded`
   (frequently in `p → ∞`, a `Low + Stage + Few` block with `q`-bounded pullback `Sites`).
5. `coreExceptional_surgery_blocks_forced_many`: pointwise forced-crowding
   obstruction on every `c ∈ coreExceptional` — every `Low + Stage + Few` block
   at large period `p` is forced to satisfy `Many c H m δ K q` for arbitrarily large `q`.
6. `doubling_itinerary_orbit_disjoint_and_forward_invariant`: unconditional
   forward-invariance, intermediate avoidance, and pairwise orbit disjointness for
   every real period-doubling `Doubling.Itinerary t` at all levels `j : ℕ`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.QuadTransferRealCoverageSurgeryBlocksBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Surgery.Blocks
open MandelbrotArea.Periods.Surgery.OneBranch
open MandelbrotArea.Periods.Surgery.SingleDeep
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Surgery.FiniteSheet
open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Doubling

/-- Pointwise real-slice obstruction on `coreExceptional`: no real parameter in
`coreExceptional` can frequently admit `HasLevel (c : ℂ) q` together with either
`Return.Pass (c : ℂ) (q - 1)` or `RealBounds.Gap c q`. -/
public theorem coreExceptional_real_not_frequently_pass_or_gap {c : ℝ}
    (hc : (c : ℂ) ∈ coreExceptional) :
    ¬ ∃ᶠ q : ℕ in atTop, Renorm.HasLevel (c : ℂ) q ∧
      (Return.Pass (c : ℂ) (q - 1) ∨ RealBounds.Gap c q) := by
  intro hfreq
  exact hc.2.2.2.2.2.2 (RealBounds.coverage hfreq).2

/-- Eventually for every real parameter `(c : ℂ) ∈ coreExceptional`, every
sufficiently large renormalization level `q` must violate BOTH `Return.Pass`
and `RealBounds.Gap`. -/
public theorem coreExceptional_real_eventually_no_pass_and_no_gap {c : ℝ}
    (hc : (c : ℂ) ∈ coreExceptional) :
    ∀ᶠ q : ℕ in atTop, Renorm.HasLevel (c : ℂ) q →
      ¬ Return.Pass (c : ℂ) (q - 1) ∧ ¬ RealBounds.Gap c q := by
  have h := Filter.not_frequently.mp (coreExceptional_real_not_frequently_pass_or_gap hc)
  filter_upwards [h] with q hq hlev
  exact ⟨fun hp ↦ hq ⟨hlev, Or.inl hp⟩, fun hg ↦ hq ⟨hlev, Or.inr hg⟩⟩

/-- Real-slice `HasLevel ∧ (Return.Pass ∨ Gap)` implies `InfiniteReturns`,
`exceptional`, `Ample`, and uniform period-`q` hyperbolic component score `≤ 16512^2`. -/
public theorem real_frequently_pass_or_gap_infinite_ample_and_score {c : ℝ}
    (h : ∃ᶠ q : ℕ in atTop, Renorm.HasLevel (c : ℂ) q ∧
      (Return.Pass (c : ℂ) (q - 1) ∨ RealBounds.Gap c q)) :
    Renorm.InfiniteReturns (c : ℂ) ∧ (c : ℂ) ∈ exceptional ∧ Ample (c : ℂ) ∧
    ∀ q : ℕ, Renorm.HasLevel (c : ℂ) q →
      (Return.Pass (c : ℂ) (q - 1) ∨ RealBounds.Gap c q) →
      ∃ U : ↑components, period U = q ∧ score (c : ℂ) U ≤ 16512 ^ 2 := by
  have hu : Renorm.UnboundedLevels (c : ℂ) := h.mono (fun _ t ↦ t.1)
  obtain ⟨hex, hamp⟩ := RealBounds.coverage h
  refine ⟨hu.infinite, hex, hamp, fun q hlev hpg ↦ ?_⟩
  exact (show RealBounds.Row c q from ⟨hu, Or.inr hlev⟩).center hpg

/-- Zero-area elimination of the `Surgery.Blocks.bounded` sub-locus inside
`Renorm.InfiniteReturns`: parameters admitting bounded-contact `Low + Stage + Few`
blocks along arbitrarily large periods `p → ∞` are `Ample` and have `volume = 0`. -/
public theorem infiniteReturns_surgery_blocks_bounded_contacts_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (A δ : ℝ) (ℓ q : ℕ), 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < ℓ ∧
        ∃ᶠ p : ℕ in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
          Low c A (p + m) ∧ Stage c H m δ ∧ Few c H m δ ℓ ∧
          ∀ i < m, ∀ g,
            Pull c ((1 + δ) * dist c (Periods.central H).val) i g →
            Sites c ((1 + δ) * dist c (Periods.central H).val) p q g} = 0 := by
  refine measure_mono_null ?_ ample_null
  rintro c ⟨hc, A, δ, ℓ, q, hA, hδ0, hδ1, hℓ, hfreq⟩
  exact ⟨hc.exceptional_mem.1,
    Surgery.Blocks.bounded hc.exceptional_mem hA hδ0 hδ1 hℓ q hfreq⟩

/-- Forced `Many`-contact crowding obstruction on every `c ∈ coreExceptional`:
every `Low + Stage + Few` block at sufficiently large period `p` must exhibit
`Many c H m δ K q` for arbitrarily large `q`. -/
public theorem coreExceptional_surgery_blocks_forced_many {c : ℂ}
    (hc : c ∈ coreExceptional) {A δ : ℝ} {ℓ : ℕ}
    (hA : 1 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hℓ : 0 < ℓ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, ∀ᶠ p : ℕ in atTop, ∀ (H : ↑components) (m : ℕ),
      period H = p → Low c A (p + m) → Stage c H m δ → Few c H m δ ℓ →
      Many c H m δ K q :=
  Surgery.Blocks.forced hc.1 hc.2.2.2.2.2.2 hA hδ0 hδ1 hℓ

/-- Unconditional dynamical invariance, intermediate avoidance, and pairwise orbit
disjointness for every real period-doubling `Doubling.Itinerary t` at every level `j`. -/
public theorem doubling_itinerary_orbit_disjoint_and_forward_invariant {t : ℝ}
    (d : Doubling.Itinerary t) (j : ℕ) :
    MapsTo ((quad (-(t : ℂ)))^[2 ^ j]) (Doubling.core t j) (Doubling.core t j) ∧
    (∀ b : ℕ, 0 < b → b < 2 ^ j → ∀ x ∈ Doubling.core t j,
      (quad (-(t : ℂ)))^[b] x ∉ Doubling.core t j) ∧
    (∀ {i k : ℕ}, i < k → k < 2 ^ j →
      Disjoint ((quad (-(t : ℂ)))^[i] '' Doubling.core t j)
        ((quad (-(t : ℂ)))^[k] '' Doubling.core t j)) :=
  ⟨d.maps j, d.avoid j, fun hik hk ↦ d.restrictive j hik hk⟩

end
end MandelbrotArea.Periods.QuadTransferRealCoverageSurgeryBlocksBridge
