module

public import MandelbrotArea.QuadTransferSpanMarkedControlGapBridge
public import MandelbrotArea.SpanUniversal

/-!
# Pass 98: Universal/Upper-Bound Span Change Nullity, Hadamard Strip Transfer, Wall Bounds, and Extension Barriers

Bridges prebuilt `SpanStrip`, `SpanTransfer`, `SpanWall`, `SpanHalf`, `SpanInterior`,
`SpanExtension`, `SpanExclude`, `SpanChange`, and `SpanUniversal` onto
`Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_span_change_locus_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting arbitrarily small `Control c j u` precritical landings whose
   depth-`j + 1` stopping radius exceeds `(1 + 3 * ε) * reach c z n` for any `ε ∈ (0, 1/4]`,
   `k ≥ 8` with `400 ≤ k * ε`, and `A > 0`.
2. `coreExceptional_span_change_radius_lock`: every `c ∈ coreExceptional` with
   `InfiniteReturns c` has a positive threshold `δ > 0` locking every `Control c j u`
   precritical landing with `‖z‖ < δ` to `Ramified.radius c z n (j + 1) ≤ (1 + 3 * ε) * reach c z n`.
3. `infiniteReturns_universal_span_change_null`: unconditional (no `Control` hypothesis)
   zero-area elimination via `Span.universal` at scale `u = 1 / (16 * 8 ^ j)`, plus the
   corresponding `coreExceptional` universal radius lock.
4. `infiniteReturns_of_upper_span_change_null`: polynomial-derivative-bound zero-area
   elimination via `Span.of_upper` at scale `u = 1 / L` whenever `16 ≤ L`, `(j + 1)^3 ≤ L`,
   and `∀ i ≤ j, ‖dyn c i‖ ≤ L`.
5. `span_universal_wall_and_transfer_package`: packages `Span.universal` with
   `Span.Control.wall`, `Span.Control.away`, `Span.Control.tiny`, and `Span.transfer`
   (Hadamard strip transfer from `closedBall c (r / 4)` to `closedBall c ((1 + ε) * r)`).
6. `span_extension_radius_drop_and_barrier`: packages `Span.Control.extended`,
   `Span.Control.change`, `Span.Control.barrier`, and `Span.Control.exclude` for
   controlled precritical landings exceeding `(1 + 3 * ε) * reach c z n`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferSpanUniversalWallTransferBridge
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

/-- **Zero-area elimination of the `Span.from_change` locus inside `InfiniteReturns`:**
Parameters with `InfiniteReturns c` admitting arbitrarily small controlled precritical zeros
whose depth-`j + 1` radius exceeds `(1 + 3 * ε) * reach c z n` are `Ample` and hence have
Lebesgue measure zero. -/
public theorem infiniteReturns_span_change_locus_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (k : ℕ) (ε A : ℝ), 8 ≤ k ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 400 ≤ (k : ℝ) * ε ∧ 0 < A ∧
        ∀ δ : ℝ, 0 < δ → ∃ (n j : ℕ) (z : ℂ) (u : ℝ), Control c j u ∧
          j + 1 < n ∧ (quad c)^[n] z = 0 ∧ ‖z‖ < δ ∧ ‖mulAt c z n‖ ≤ A ∧
          ‖z‖ ≤ u ^ (4 * k) ∧ 2 * reach c z n ≤ u ^ (2 * (k + 2)) ∧
          (1 + 3 * ε) * reach c z n < Ramified.radius c z n (j + 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, k, ε, A, hk, hε0, hε4, hkε, hA, hchange⟩
  exact ⟨hinf, Span.from_change hinf hk hε0 hε4 hkε hA hchange⟩

/-- **Pointwise `coreExceptional` radius lock from `Span.from_change`:**
Every `c ∈ coreExceptional` with `InfiniteReturns c` has a positive threshold `δ > 0` below
which no controlled precritical zero with bounded multiplier `‖mulAt c z n‖ ≤ A` can exceed
`(1 + 3 * ε) * reach c z n` at depth `j + 1`. -/
public theorem coreExceptional_span_change_radius_lock
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    {k : ℕ} {ε A : ℝ} (hk : 8 ≤ k) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hkε : 400 ≤ (k : ℝ) * ε) (hA : 0 < A) :
    ¬ Ample c ∧
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n j : ℕ) (z : ℂ) (u : ℝ), Control c j u →
        j + 1 < n → (quad c)^[n] z = 0 → ‖z‖ < δ → ‖mulAt c z n‖ ≤ A →
        ‖z‖ ≤ u ^ (4 * k) → 2 * reach c z n ≤ u ^ (2 * (k + 2)) →
        Ramified.radius c z n (j + 1) ≤ (1 + 3 * ε) * reach c z n := by
  have hna : ¬ Ample c := hc.2.2.2.2.2.2
  refine ⟨hna, ?_⟩
  by_contra h
  push Not at h
  exact hna (Span.from_change hinf hk hε0 hε4 hkε hA h)

/-- **Unconditional universal-scale span-change nullity (`Span.universal`):**
Using `u = 1 / (16 * 8 ^ j)`, no `Control` hypothesis is required: the locus inside
`InfiniteReturns` admitting arbitrarily small universal-scale radius jumps has measure zero. -/
public theorem infiniteReturns_universal_span_change_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (k : ℕ) (ε A : ℝ), 8 ≤ k ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 400 ≤ (k : ℝ) * ε ∧ 0 < A ∧
        ∀ δ : ℝ, 0 < δ → ∃ (n j : ℕ) (z : ℂ),
          j + 1 < n ∧ (quad c)^[n] z = 0 ∧ ‖z‖ < δ ∧ ‖mulAt c z n‖ ≤ A ∧
          ‖z‖ ≤ (1 / (16 * (8 : ℝ) ^ j)) ^ (4 * k) ∧
          2 * reach c z n ≤ (1 / (16 * (8 : ℝ) ^ j)) ^ (2 * (k + 2)) ∧
          (1 + 3 * ε) * reach c z n < Ramified.radius c z n (j + 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_span_change_locus_null
  rintro c ⟨hinf, k, ε, A, hk, hε0, hε4, hkε, hA, hjump⟩
  refine ⟨hinf, k, ε, A, hk, hε0, hε4, hkε, hA, fun δ hδ => ?_⟩
  obtain ⟨n, j, z, hjn, hz, hlt, hmul, hzu, hru, hgt⟩ := hjump δ hδ
  exact ⟨n, j, z, 1 / (16 * (8 : ℝ) ^ j), Span.universal hinf j,
    hjn, hz, hlt, hmul, hzu, hru, hgt⟩

/-- **Polynomial-derivative-bound span-change nullity (`Span.of_upper`):**
Whenever `16 ≤ L`, `((j : ℝ) + 1) ^ 3 ≤ L`, and `∀ i ≤ j, ‖dyn c i‖ ≤ L`, `Span.of_upper`
supplies `Control c j (1 / L)`, eliminating the corresponding arbitrarily small radius-jump
locus inside `InfiniteReturns`. -/
public theorem infiniteReturns_of_upper_span_change_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (k : ℕ) (ε A : ℝ), 8 ≤ k ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧ 400 ≤ (k : ℝ) * ε ∧ 0 < A ∧
        ∀ δ : ℝ, 0 < δ → ∃ (n j : ℕ) (z : ℂ) (L : ℝ),
          16 ≤ L ∧ ((j : ℝ) + 1) ^ 3 ≤ L ∧ (∀ i ≤ j, ‖dyn c i‖ ≤ L) ∧
          j + 1 < n ∧ (quad c)^[n] z = 0 ∧ ‖z‖ < δ ∧ ‖mulAt c z n‖ ≤ A ∧
          ‖z‖ ≤ (1 / L) ^ (4 * k) ∧ 2 * reach c z n ≤ (1 / L) ^ (2 * (k + 2)) ∧
          (1 + 3 * ε) * reach c z n < Ramified.radius c z n (j + 1)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_span_change_locus_null
  rintro c ⟨hinf, k, ε, A, hk, hε0, hε4, hkε, hA, hjump⟩
  refine ⟨hinf, k, ε, A, hk, hε0, hε4, hkε, hA, fun δ hδ => ?_⟩
  obtain ⟨n, j, z, L, hL16, hLj, hdyn, hjn, hz, hlt, hmul, hzu, hru, hgt⟩ := hjump δ hδ
  exact ⟨n, j, z, 1 / L, Span.of_upper hinf hL16 hLj hdyn,
    hjn, hz, hlt, hmul, hzu, hru, hgt⟩

/-- **Universal `Span.Control` wall, away-from-zero, and Hadamard strip transfer package:**
Packages `Span.universal` at `u = 1 / (16 * 8 ^ j)` with `Span.Control.wall`,
`Span.Control.away`, `Span.Control.tiny`, and `Span.transfer`. -/
public theorem span_universal_wall_and_transfer_package
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (j : ℕ) :
    let u : ℝ := 1 / (16 * (8 : ℝ) ^ j)
    Control c j u ∧
    (∀ {w t : ℂ}, ‖w - c‖ = u ^ 8 → ‖t - c‖ ≤ u ^ 16 → u ^ 10 < ‖err c t w j‖) ∧
    (∀ {i : ℕ} {w t : ℂ}, i < j → ‖w - c‖ ≤ u ^ 8 → ‖t - c‖ ≤ u ^ 16 →
      u ^ 2 / 4 ≤ ‖(quad t)^[i] w‖) ∧
    (∀ {k : ℕ} {w t : ℂ}, 8 ≤ k → ‖w - c‖ ≤ u ^ (k + 2) → ‖t - c‖ ≤ u ^ (2 * (k + 2)) →
      ‖err c t w j‖ ≤ u ^ k) ∧
    (∀ {k : ℕ} {ε r : ℝ} {f : ℂ → ℂ} {t : ℂ},
      0 < ε → ε ≤ 1 / 4 → 400 ≤ (k : ℝ) * ε → 0 < r →
      AnalyticOnNhd ℂ f (closedBall c ((1 + 2 * ε) * r)) →
      (∀ x ∈ closedBall c ((1 + 2 * ε) * r), ‖f x‖ ≤ 8) →
      (∀ x ∈ closedBall c (r / 4), ‖f x‖ ≤ u ^ k) →
      dist t c ≤ (1 + ε) * r → ‖f t‖ ≤ u ^ 10) := by
  intro u
  have hctrl : Control c j u := Span.universal hinf j
  refine ⟨hctrl, fun hw ht => hctrl.wall hw ht, fun hi hw ht => hctrl.away hi hw ht,
    fun hk hw ht => hctrl.tiny hk hw ht,
    fun hε0 hε4 hkε hr ha h8 hs hdist =>
      Span.transfer hε0 hε4 hkε hctrl.pos hctrl.small hr ha h8 hs hdist⟩

/-- **Extension, depth-1 radius drop, barrier, and exclusion package:**
Whenever a controlled precritical zero has `(1 + 3 * ε) * reach c z n < Ramified.radius c z n (j + 1)`,
it forces a `(1 + ε) * reach` radius jump all the way to depth `1`, yields an extended `u ^ 10`-close
pullback branch `f` on `closedBall c ((1 + ε) * reach c z n)`, and enforces the `u ^ 8` barrier
on every aligned pullback `g`. -/
public theorem span_extension_radius_drop_and_barrier
    {c z : ℂ} {n j k : ℕ} {u ε : ℝ}
    (hinf : Renorm.InfiniteReturns c) (hctrl : Control c j u)
    (hjn : j + 1 < n) (hk : 8 ≤ k) (hz : (quad c)^[n] z = 0)
    (hsmall : ‖z‖ ≤ u ^ (4 * k)) (hreach : 2 * reach c z n ≤ u ^ (2 * (k + 2)))
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hkε : 400 ≤ (k : ℝ) * ε)
    (hradius : (1 + 3 * ε) * reach c z n < Ramified.radius c z n (j + 1)) :
    (1 + ε) * reach c z n < Ramified.radius c z n 1 ∧
    ∃ f : ℂ → ℂ, Pull c ((1 + 3 * ε) * reach c z n) (n - (j + 1)) f ∧
      f c = (quad c)^[j + 1] z ∧
      (∀ t, dist t c ≤ (1 + ε) * reach c z n → ‖f t - critical j c‖ ≤ u ^ 10) ∧
      (∀ {r : ℝ} {q : ℕ} {g : ℂ → ℂ} {t : ℂ},
        Pull c r q g → j ≤ q → r ≤ (1 + 3 * ε) * reach c z n →
        (q - j = n - (j + 1)) → f c = (quad c)^[j] (g c) →
        r ≤ u ^ 16 → ‖g c - c‖ < u ^ 8 →
        (∀ x ∈ ball c r, ‖f x - critical j c‖ ≤ u ^ 10) →
        t ∈ ball c r → ‖g t - c‖ < u ^ 8) := by
  have hdrop := hctrl.change hinf hjn hk hz hsmall hreach hε0 hε4 hkε hradius
  obtain ⟨f, hfpull, hfc, hfbound⟩ :=
    hctrl.extended hinf hjn hk hz hsmall hreach hε0 hε4 hkε hradius
  refine ⟨hdrop, f, hfpull, hfc, hfbound, ?_⟩
  intro r q g t hgpull hjq hr hdeg halign hru hgc hfb ht
  rw [← hdeg] at hfpull
  exact hctrl.barrier hfpull hgpull hjq hr halign hru hgc hfb ht

end
end MandelbrotArea.Periods.QuadTransferSpanUniversalWallTransferBridge
