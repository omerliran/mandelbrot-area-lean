module

public import MandelbrotArea.QuadTransferCopyTowersTailNullBridge
public import MandelbrotArea.RenormCover
public import MandelbrotArea.Renormalizations
public import MandelbrotArea.PerturbTower
public import MandelbrotArea.SurgeryTower

/-!
# Pass 77: Unbounded Quartic-Level Copy Towers, RenormCover, UnboundedLevels Buffers, and PerturbTower Eliminations

Connects prebuilt `Towers`, `RenormCover`, `Renormalizations`, `SurgeryTower`,
and `PerturbTower` directly to `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_quartic_level_tower_null`: strictly strengthens Pass 76's
   bounded-level `Neighborhoods.Tower` nullity (`K j ≤ B`) to unbounded return
   levels growing up to `O((j + 1)^{1/4})` (`(K j)^4 ≤ B * (j + 1)`), via
   `Neighborhoods.Level.area` and `Neighborhoods.linear_null`.
2. `infiniteReturns_renormCover_inner_null`: eliminates the `RenormCover.Inner` +
   `Return.Pass` sub-locus of `InfiniteReturns` with `δ / (j + 1)` depth decay.
3. `coreExceptional_not_frequently_inner_and_pass`: pointwise obstruction on
   `coreExceptional` ruling out `∃ᶠ n, Renorm.Inner c n δ ∧ Return.Pass c n`
   for every `δ > 0`.
4. `unboundedLevels_infinite_no_repeat_and_buffer`: every `Renorm.UnboundedLevels c`
   parameter satisfies `InfiniteReturns c`, has no critical-orbit repetitions, and
   carries a uniform `Surgery.Tower.Buffer c q U δ` at every `Level c q U V`
   forcing `q ∣ period V'` on tracked hyperbolic centers.
5. `perturbModel_deep_coverage_null`: the transported `Perturbation.Model`
   deep-coverage locus lies in `PrimitiveInfinite ∩ Ample`, is disjoint from
   `coreExceptional`, and has planar Lebesgue measure `0`.
6. `infiniteReturns_volume_eq_core_thin_and_linearCover_criterion`: exact measure
   identity `volume {InfiniteReturns} = volume {InfiniteReturns ∩ coreExceptional ∩ W.Thin}`
   for any `W : Neighborhoods`, together with the `W.LinearCover` zero-area criterion.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.QuadTransferRenormCoverTowerBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Surgery

/-- Unbounded quartic-level copy-tower nullity:
Strictly generalizes Pass 76's bounded-level tower theorem (`K j ≤ B`) to
unbounded return-level sequences growing as fast as `O((j + 1)^{1/4})`
(i.e. `(K j)^4 ≤ B * (j + 1)` eventually). -/
public theorem infiniteReturns_quartic_level_tower_null (W : Periods.Neighborhoods) :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (T : W.Tower c) (K : ℕ → ℝ) (B : ℝ),
        0 < B ∧ (∀ j, W.Level (T.component j) (K j)) ∧
        ∀ᶠ j in atTop, (K j) ^ 4 ≤ B * ((j : ℝ) + 1)} = 0 := by
  refine measure_mono_null ?_ W.linear_null
  rintro c ⟨_, T, K, B, hB, hK, hbound⟩
  refine ⟨T.component, 4096 * B, T.distinct, by positivity, T.hit, ?_⟩
  filter_upwards [hbound] with j hj
  have harea := (hK j).area
  have hmul : 4096 * (K j) ^ 4 ≤ 4096 * B * ((j : ℝ) + 1) := by
    calc
      4096 * (K j) ^ 4 ≤ 4096 * (B * ((j : ℝ) + 1)) := by nlinarith
      _ = 4096 * B * ((j : ℝ) + 1) := by ring
  exact harea.trans (mul_le_mul_of_nonneg_right hmul measureReal_nonneg)

/-- `RenormCover.Inner` + `Return.Pass` zero-area elimination inside `InfiniteReturns`:
Any `InfiniteReturns` parameter admitting a strictly increasing sequence of
quadratic-like restrictions with inner-depth decay `δ / (j + 1)` and `Return.Pass`
has measure zero. -/
public theorem infiniteReturns_renormCover_inner_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (q : ℕ → ℕ) (δ : ℝ), StrictMono q ∧ 0 < δ ∧
        (∀ j, Renorm.Inner c (q j) (δ / ((j : ℝ) + 1))) ∧
        (∀ j, Return.Pass c (q j))} = 0 := by
  refine measure_mono_null ?_ Renorm.dynamic_null
  rintro c ⟨hc, q, δ, hmono, hδ, hinner, hpass⟩
  exact ⟨hc.exceptional_mem.1, q, δ, hmono, hδ, hinner, hpass⟩

/-- Pointwise `RenormCover.Inner` obstruction on `coreExceptional`:
No parameter in `coreExceptional` can satisfy `Renorm.Inner c n δ ∧ Return.Pass c n`
frequently along `n → ∞` for any `δ > 0`. -/
public theorem coreExceptional_not_frequently_inner_and_pass {c : ℂ}
    (hc : c ∈ coreExceptional) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ᶠ n : ℕ in atTop, Renorm.Inner c n δ ∧ Return.Pass c n := by
  intro hfreq
  exact hc.2.2.2.2.2.2 (Renorm.coverage_frequently hδ hfreq)

/-- Unconditional structural bridge for `Renorm.UnboundedLevels`:
Every `UnboundedLevels c` parameter (covering both primitive and satellite
renormalization towers) satisfies `InfiniteReturns c`, has no critical-orbit
repetitions, and at every `Level c q U V` admits a uniform tracking buffer
`Surgery.Tower.Buffer c q U δ` forcing `q ∣ period V'` on tracked centers. -/
public theorem unboundedLevels_infinite_no_repeat_and_buffer {c : ℂ}
    (h : Renorm.UnboundedLevels c) :
    Renorm.InfiniteReturns c ∧
    (∀ n i : ℕ, 0 < i → (quad c)^[i] ((quad c)^[n] 0) ≠ (quad c)^[n] 0) ∧
    (∀ {q : ℕ} {U V : Set ℂ}, Renorm.Level c q U V →
      ∃ δ : ℝ, Surgery.Tower.Buffer c q U δ ∧
        ∀ (W : ↑components) (n : ℕ),
          Surgery.Tower.tracks c (central W).val n δ →
          period W ≤ n + 1 → q ∣ period W) := by
  refine ⟨h.infinite, fun n i hi ↦ h.no_repeat n hi, ?_⟩
  intro q U V hlev
  obtain ⟨δ, hbuf⟩ := Surgery.Tower.buffer h.infinite hlev
  exact ⟨δ, hbuf, fun W n htr hper ↦ hbuf.center_divides htr hper⟩

/-- Transported `Perturbation.Model` deep-coverage nullity:
For any perturbation model `A : Perturbation.Model H T e`, the image under
`A.transform` of `closure attracting` parameters that are `ArbitrarilyDeep`
and satisfy a power-law component score bound with `δ * (1 + ‖e‖) ≤ 1 - ‖e‖`
lies in `PrimitiveInfinite ∩ Ample`, is disjoint from `coreExceptional`,
and has planar Lebesgue measure `0`. -/
public theorem perturbModel_deep_coverage_null
    {H : ↑components} {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ}
    (A : Perturbation.Model H T e) :
    volume {c : ℂ | ∃ x ∈ closure attracting,
      c = A.transform x ∧
      Perturbation.ArbitrarilyDeep x ∧
      ∃ (C : ℕ → ↑components) (K δ : ℝ),
        Injective C ∧ 0 < K ∧ δ * (1 + ‖e‖) ≤ 1 - ‖e‖ ∧
        ∀ j : ℕ, score x (C j) ≤ K * ((j : ℝ) + 1) ^ δ} = 0 := by
  refine measure_mono_null ?_ ample_null
  rintro c ⟨x, hx, rfl, hdeep, C, K, δ, hinj, hK, hδ, hscore⟩
  have hdc := A.deep_coverage hx hdeep hinj hK hδ hscore
  exact ⟨hdc.1.infinite.exceptional_mem.1, hdc.2⟩

/-- Exact `W.Thin` core reduction and `W.LinearCover` zero-area criterion on `InfiniteReturns`:
For every `W : Periods.Neighborhoods`, `volume {InfiniteReturns}` equals
`volume {c | InfiniteReturns c ∧ c ∈ coreExceptional ∧ W.Thin c}`; consequently,
if a.e. `InfiniteReturns` parameter admits a `W.LinearCover`, then
`volume {c : ℂ | Renorm.InfiniteReturns c} = 0`. -/
public theorem infiniteReturns_volume_eq_core_thin_and_linearCover_criterion
    (W : Periods.Neighborhoods) :
    (volume {c : ℂ | Renorm.InfiniteReturns c} =
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ coreExceptional ∧ W.Thin c}) ∧
    ((∀ᵐ c : ℂ ∂volume, Renorm.InfiniteReturns c → W.LinearCover c) →
      volume {c : ℂ | Renorm.InfiniteReturns c} = 0) := by
  constructor
  · have hcore :
        volume {c : ℂ | Renorm.InfiniteReturns c} =
        volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ coreExceptional} := by
      apply measure_congr
      rw [eventuallyEqSet_iff]
      filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_core] with c hc
      exact ⟨fun h ↦ ⟨h, hc.mp h.exceptional_mem⟩, fun h ↦ h.1⟩
    rw [hcore]
    apply measure_congr
    rw [eventuallyEqSet_iff]
    filter_upwards [W.thin_ae] with c hthin
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hthin⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  · intro hcov
    have hnull : ∀ᵐ c : ℂ ∂volume, ¬ Renorm.InfiniteReturns c := by
      filter_upwards [hcov, W.thin_ae] with c hc hthin hinf
      exact W.no_linear_cover hthin (hc hinf)
    simpa [ae_iff] using hnull

end
end MandelbrotArea.Periods.QuadTransferRenormCoverTowerBridge
