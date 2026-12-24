module

public import MandelbrotArea.QuadTransferKoebeLipschitzSupplyBridge
public import MandelbrotArea.SpanSynchronization
public import MandelbrotArea.LandingCases

/-!
# Pass 84: Radius-Change Nullity, Next-Stop Shell Compression, Logarithmic-Span Synchronization, and Passage Dichotomies on `Synchronized ∩ coreExceptional`

Bridges prebuilt `RamifiedSynchronization`, `SpanSynchronization`, `LandingFailure`,
and `LandingCases` directly into `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_radius_change_null`: eliminates all `InfiniteReturns` parameters
   exhibiting a uniform radius jump `(1 + ε) * reach c z n < radius c z n j` along
   arbitrarily small bounded-derivative precritical points (`volume = 0`).
2. `coreExceptional_radius_ratio_and_next_stop`: on every `InfiniteReturns c` in
   `coreExceptional`, proves `radius / reach → 1` along any bounded-derivative
   precritical sequence `Z i → 0`, and forces a strictly smaller-period stopping
   component `G` in the thin shell `(dist c H, (1 + ε) * dist c H]`.
3. `coreExceptional_span_logarithmic_synchronization`: forces `(1 + ε)`-synchronization
   across all logarithmic-depth prefixes `i ≤ j + 1` on every `InfiniteReturns c` in
   `coreExceptional`.
4. `infiniteReturns_span_logarithmic_desync_null`: zero-area elimination inside
   `InfiniteReturns` of all parameters violating logarithmic-depth synchronization.
5. `coreExceptional_all_passages_dichotomy`: forces every small passage
   `Previous c k q (2 * size c q)` on `coreExceptional` into either a derivative jump
   `A * ‖dyn c k‖ < ‖dyn c q‖` or a synchronized `Slow ∧ Both` precritical landing.
6. `infiniteReturns_no_synchronized_ample_and_null`: via `Factor.twelve` and
   `LandingCases.criterion`, proves `InfiniteReturns c → (∀ A > 0, ¬ Synchronized c A) → Ample c`
   and `volume {c | InfiniteReturns c ∧ ∀ A > 0, ¬ Synchronized c A} = 0`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferSynchronizedRadiusSpanBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap.RigidReturn

/-- **Zero-area elimination of uniform radius jumps inside `Renorm.InfiniteReturns`:**
Any `InfiniteReturns` parameter admitting arbitrarily small bounded-derivative
precritical points with `(1 + ε) * reach c z n < Ramified.radius c z n j` is `Ample`,
so the locus has planar Lebesgue measure `0`. -/
public theorem infiniteReturns_radius_change_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (j : ℕ) (A ε : ℝ), 0 < A ∧ 0 < ε ∧
        ∀ b : ℝ, 0 < b → ∃ n z, j < n ∧ (quad c)^[n] z = 0 ∧ ‖z‖ < b ∧
          ‖mulAt c z n‖ ≤ A ∧ (1 + ε) * reach c z n < Ramified.radius c z n j} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hc, j, A, ε, hA, hε, hjump⟩
  exact ⟨hc, Ramified.from_change hc j hA hε hjump⟩

/-- **Radius-ratio convergence to `1` and next-stop thin-shell compression on `coreExceptional`:** -/
public theorem coreExceptional_radius_ratio_and_next_stop {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional) :
    (∀ {ι : Type*} {l : Filter ι} {Z : ι → ℂ} {N : ι → ℕ} {j : ℕ} {A : ℝ},
      0 < A → Tendsto Z l (𝓝 0) →
      (∀ᶠ i in l, j < N i ∧ (quad c)^[N i] (Z i) = 0 ∧ ‖mulAt c (Z i) (N i)‖ ≤ A) →
      Tendsto (fun i ↦ Ramified.radius c (Z i) (N i) j / reach c (Z i) (N i)) l (𝓝 1)) ∧
    (∀ (N : ℕ) {A ε : ℝ}, 0 < A → 0 < ε →
      ∃ b : ℝ, 0 < b ∧ ∀ {n : ℕ} {z : ℂ} {H : ↑components},
        (quad c)^[n] z = 0 → ‖z‖ < b → ‖mulAt c z n‖ ≤ A →
        Stops c z n H → n ≤ period H + N →
        ∃ G : ↑components, Stops c ((quad c)^[n - period H + 1] z) (period H - 1) G ∧
          period G < period H ∧
          dist c (central H).val < dist c (central G).val ∧
          dist c (central G).val ≤ (1 + ε) * dist c (central H).val) := by
  have hna : ¬ Ample c := hc.2.2.2.2.2.2
  refine ⟨fun hA hZ hm ↦ Ramified.radius_ratio hinf hna _ hA hZ hm, ?_⟩
  intro N A ε hA hε
  exact Ramified.next_stop hinf hna N hA hε

/-- **Logarithmic-depth prefix synchronization on `coreExceptional`:**
For every `InfiniteReturns c` in `coreExceptional`, `A > 0`, and `ε > 0`, there exist
`k ≥ 8` and `b > 0` synchronizing `Ramified.radius c z n i ≤ (1 + ε) * reach c z n`
for all `i ≤ j + 1` along every logarithmic-depth precritical landing. -/
public theorem coreExceptional_span_logarithmic_synchronization {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ k : ℕ, 8 ≤ k ∧ ∃ b : ℝ, 0 < b ∧ ∀ {n j : ℕ} {z : ℂ},
      j + 1 < n → (quad c)^[n] z = 0 → ‖z‖ < b → ‖mulAt c z n‖ ≤ A →
      ‖z‖ * (16 * 8 ^ j) ^ (4 * k) ≤ 1 →
      2 * reach c z n * (16 * 8 ^ j) ^ (2 * (k + 2)) ≤ 1 →
      ∀ i ≤ j + 1, Ramified.radius c z n i ≤ (1 + ε) * reach c z n :=
  Ramified.Span.logarithmic hinf hc.2.2.2.2.2.2 hA hε

/-- **Zero-area elimination of logarithmic-depth desynchronization inside `InfiniteReturns`:** -/
public theorem infiniteReturns_span_logarithmic_desync_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ∀ k : ℕ, 8 ≤ k → ∀ b : ℝ, 0 < b →
        ∃ n j : ℕ, ∃ z : ℂ, j + 1 < n ∧ (quad c)^[n] z = 0 ∧ ‖z‖ < b ∧
          ‖mulAt c z n‖ ≤ A ∧ ‖z‖ * (16 * 8 ^ j) ^ (4 * k) ≤ 1 ∧
          2 * reach c z n * (16 * 8 ^ j) ^ (2 * (k + 2)) ≤ 1 ∧
          ∃ i ≤ j + 1, (1 + ε) * reach c z n < Ramified.radius c z n i} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, A, ε, hA, hε, hdesync⟩
  refine ⟨hinf, ?_⟩
  by_contra hna
  obtain ⟨k, hk, b, hb, hsync⟩ := Ramified.Span.logarithmic hinf hna hA hε
  obtain ⟨n, j, z, hjn, hz0, hzb, hmul, h1, h2, i, hi, hgt⟩ := hdesync k hk b hb
  exact hgt.not_ge (hsync hjn hz0 hzb hmul h1 h2 i hi)

/-- **All-passages derivative-jump vs synchronized-landing dichotomy on `coreExceptional`:** -/
public theorem coreExceptional_all_passages_dichotomy {c : ℂ}
    (hinf : Renorm.InfiniteReturns c) (hc : c ∈ coreExceptional)
    {A ε : ℝ} (hA : 0 < A) (N : ℕ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {k q : ℕ}, Previous c k q (2 * size c q) → size c q < r →
      A * ‖dyn c k‖ < ‖dyn c q‖ ∨ ∃ z : ℂ, ‖z‖ ≤ 6 * 10 ^ 60 * size c q ∧
        Slow c z (q - k) (24 * 10 ^ 60 * A) 12 ∧ Both c z (q - k) N ε :=
  Landing.all_passages hinf hc.2.2.2.2.2.2 hA N hε

/-- **Unconditional `Ample` and zero-area elimination when `Synchronized c A` fails for all `A > 0`:** -/
public theorem infiniteReturns_no_synchronized_ample_and_null :
    (∀ c : ℂ, Renorm.InfiniteReturns c → (∀ A : ℝ, 0 < A → ¬ Synchronized c A) → Ample c) ∧
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ ∀ A : ℝ, 0 < A → ¬ Synchronized c A} = 0 := by
  have hamp : ∀ c : ℂ, Renorm.InfiniteReturns c →
      (∀ A : ℝ, 0 < A → ¬ Synchronized c A) → Ample c := by
    intro c hc hno
    obtain ⟨A, hA, hsup⟩ := Factor.twelve
    exact Landing.criterion hc ⟨A, hA, hsup c hc⟩ hno
  exact ⟨hamp, measure_mono_null (fun c h ↦ And.intro h.1 (hamp c h.1 h.2)) infiniteReturns_ample_null⟩

end
end MandelbrotArea.Periods.QuadTransferSynchronizedRadiusSpanBridge
