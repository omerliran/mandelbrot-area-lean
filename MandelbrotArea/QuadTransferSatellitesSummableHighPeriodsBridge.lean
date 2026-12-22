module

public import MandelbrotArea.QuadTransferRenormCoverTowerBridge
public import MandelbrotArea.InfiniteSatellites
public import MandelbrotArea.HighPeriods
public import MandelbrotArea.SummableLevels

/-!
# Pass 78: Infinite Satellite Chains, Summable-Orbit Transversality/Depth Degeneration, Real Divergence, and High-Period Tower Exclusions

Bridges prebuilt `InfiniteSatellites`, `SatelliteChain`, `SummableLevels`,
`SummableGrowth`, `BoundedRotation`, and `HighPeriods` into `Renorm.InfiniteReturns`
and `coreExceptional`:

1. `infiniteReturns_satellite_chain_null`: eliminates all limits of genuine
   infinite satellite chains (including all uncountable `NeutralCycle.Fast L`
   families) inside `InfiniteReturns` (`volume = 0`).
2. `coreExceptional_not_satellite_chain_exp_radii`: rules out satellite chains
   with exponentially bounded continuation radii on `coreExceptional` via `Ample`.
3. `infiniteReturns_summable_transversality_and_depth_degeneration`: for any
   `InfiniteReturns c` with `Summable (fun n ↦ ‖(dyn c n)⁻¹‖)`, deduces
   `SummableOrbit.Regular c`, Avila's nonvanishing ratio limit, `Summable (response c)`,
   eighth-power summability of `SummableOrbit.Depth`, and uniform depth degeneration.
4. `real_unboundedLevels_not_summable_and_not_expanding`: on the real slice,
   every `UnboundedLevels (t : ℂ)` parameter has divergent `‖(dyn (t:ℂ) i)⁻¹‖`,
   divergent `response (t : ℂ)`, and `¬Expanding (t : ℂ)`.
5. `infiniteReturns_high_periods_locally_uniform`: locally uniform exclusion of
   all periods `1 ≤ i ≤ m` from high-period `Renorm.Level` towers near any
   `InfiniteReturns c`.
6. `renorm_level_tower_periodic_nonrepelling_and_infiniteReturns_exclusion`:
   global uniform multiplier ceiling `‖mulAt a x i‖ ≤ r` for large `q`, forcing
   `‖mulAt a x i‖ ≤ 1` for any periodic point lying in arbitrarily high-period
   `Level` towers, and excluding all periodic points from high-period towers
   whenever `InfiniteReturns a`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.QuadTransferSatellitesSummableHighPeriodsBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.NeutralCycle
open MandelbrotArea.Periods.SummableOrbit

/-- Zero-area elimination of all limits of genuine infinite satellite chains
(and in particular every uncountable `NeutralCycle.Fast L` family) inside
`Renorm.InfiniteReturns`. -/
public theorem infiniteReturns_satellite_chain_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (V : ℕ → ↑components) (r : ℕ → ℝ),
        NeutralCycle.Chain V r ∧ NeutralCycle.Lands V c} = 0 ∧
    ∀ L : ℕ → ℕ,
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ NeutralCycle.Fast L c} = 0 := by
  refine ⟨measure_mono_null (fun _ h ↦ h.2) NeutralCycle.chain_null, fun L ↦ ?_⟩
  exact measure_mono_null (fun _ h ↦ h.2) (NeutralCycle.fast_null L)

/-- Pointwise obstruction on `coreExceptional`: no `coreExceptional` parameter
can be the limit of a satellite chain with exponentially bounded continuation radii. -/
public theorem coreExceptional_not_satellite_chain_exp_radii {c : ℂ}
    (hc : c ∈ coreExceptional) {V : ℕ → ↑components} {r : ℕ → ℝ}
    (hch : NeutralCycle.Chain V r) (hland : NeutralCycle.Lands V c)
    {K : ℝ} (hK : 0 < K) :
    ¬ ∀ n : ℕ, Real.exp (-(K * ((n : ℝ) + 1))) ≤ r n := by
  intro hexp
  exact hc.2.2.2.2.2.2 (hch.coverage hland hK hexp)

/-- Summable-orbit transversality, response summability, and target-depth
degeneration for `Renorm.InfiniteReturns` parameters with summable `‖(dyn c n)⁻¹‖`. -/
public theorem infiniteReturns_summable_transversality_and_depth_degeneration {c : ℂ}
    (hc : Renorm.InfiniteReturns c)
    (hsum : Summable (fun n : ℕ ↦ ‖(dyn c n)⁻¹‖)) :
    SummableOrbit.Regular c ∧
    (∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun n ↦ deriv (critical n) c / dyn c n) atTop (𝓝 L)) ∧
    Summable (SummableOrbit.response c) ∧
    (∀ {q : ℕ → ℕ} {d : ℕ → ℝ}, StrictMono q →
      (∀ i, SummableOrbit.Depth c (q i) (d i)) → Summable (fun i ↦ d i ^ 8)) ∧
    (∀ {d : ℝ}, 0 < d → ∀ᶠ n in atTop, ∀ y, SummableOrbit.Depth c n y → y < d) := by
  have hreg : SummableOrbit.Regular c := ⟨hc.exceptional_mem.1, hc.nonzero, hsum⟩
  refine ⟨hreg, hreg.ratio, hreg.comparison, ?_, ?_⟩
  · intro q d hmono hdepth
    exact SummableOrbit.depth_sum hreg hmono hdepth
  · intro d hd
    exact SummableOrbit.degenerates hreg hd

/-- On the real slice, every `Renorm.UnboundedLevels (t : ℂ)` parameter has
divergent `‖(dyn (t : ℂ) i)⁻¹‖`, divergent `response (t : ℂ)`, and `¬Expanding (t : ℂ)`. -/
public theorem real_unboundedLevels_not_summable_and_not_expanding {t : ℝ}
    (h : Renorm.UnboundedLevels (t : ℂ)) :
    ¬ Summable (fun i : ℕ ↦ ‖(dyn (t : ℂ) i)⁻¹‖) ∧
    ¬ Summable (SummableOrbit.response (t : ℂ)) ∧
    ¬ Expanding (t : ℂ) := by
  obtain ⟨hdiv, hresp⟩ := SummableOrbit.real_divergence h
  refine ⟨hdiv, hresp, fun hexp ↦ hdiv (expanding_data hexp).2⟩

/-- Locally uniform high-period exclusion near any `Renorm.InfiniteReturns` parameter:
for every period ceiling `m`, all sufficiently high-period `Renorm.Level` towers
in a neighborhood of `c` avoid all periodic points of period `1 ≤ i ≤ m`. -/
public theorem infiniteReturns_high_periods_locally_uniform {c : ℂ}
    (hc : Renorm.InfiniteReturns c) (m : ℕ) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝 c, ∀ q ≥ N, ∀ U V, Renorm.Level z q U V →
      ∀ x ∈ Renorm.Envelope.tower z q U, ∀ i : ℕ, 0 < i → i ≤ m → point z x i ≠ x :=
  Renorm.Envelope.high_periods hc m

/-- Arbitrarily high-period renormalization towers force periodic points to be
non-repelling (`‖mulAt a x i‖ ≤ 1`), hence are completely disjoint from periodic
points whenever `Renorm.InfiniteReturns a` holds. -/
public theorem renorm_level_tower_periodic_nonrepelling_and_infiniteReturns_exclusion
    {a x : ℂ} {i : ℕ} (hi : 0 < i) (hper : point a x i = x) :
    ((∀ N : ℕ, ∃ q ≥ N, ∃ U V, Renorm.Level a q U V ∧ x ∈ Renorm.Envelope.tower a q U) →
      ‖mulAt a x i‖ ≤ 1) ∧
    (Renorm.InfiniteReturns a →
      ∃ N : ℕ, ∀ q ≥ N, ∀ U V, Renorm.Level a q U V → x ∉ Renorm.Envelope.tower a q U) := by
  constructor
  · intro hhigh
    by_contra! hgt
    obtain ⟨r, hr1, hrlt⟩ := exists_between hgt
    obtain ⟨N, hN⟩ := Renorm.Envelope.small_multiplier hi hr1
    obtain ⟨q, hq, U, V, hlev, hmem⟩ := hhigh N
    exact hrlt.not_ge (hN a q hq U V hlev x hmem hper)
  · intro hinf
    obtain ⟨N, hN⟩ := Renorm.Envelope.high_periods hinf i
    refine ⟨N, fun q hq U V hlev hmem ↦ ?_⟩
    exact (hN.self_of_nhds q hq U V hlev x hmem i hi le_rfl) hper

end
end MandelbrotArea.Periods.QuadTransferSatellitesSummableHighPeriodsBridge
