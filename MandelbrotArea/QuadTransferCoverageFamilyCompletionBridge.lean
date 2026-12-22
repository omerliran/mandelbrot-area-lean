module

public import MandelbrotArea.QuadTransferPairRamifiedOriginPerturbBridge
public import MandelbrotArea.Coverage
public import MandelbrotArea.RadicalCoverage
public import MandelbrotArea.ResidueCoverage
public import MandelbrotArea.RouteCoverage
public import MandelbrotArea.RowCoverage
public import MandelbrotArea.SampleCoverage
public import MandelbrotArea.SecantCoverage
public import MandelbrotArea.SegmentCoverage
public import MandelbrotArea.SignedCoverage
public import MandelbrotArea.SpacingCoverage
public import MandelbrotArea.TipCoverage
public import MandelbrotArea.ContactCoverageTest

/-!
# Pass 115: Final Twelvefold `*Coverage*` Completion Bridge (100% of Prebuilt Coverage Modules)

Bridges the final twelve unbridged prebuilt `*Coverage*` modules in the repository (`Coverage`,
`RadicalCoverage`, `ResidueCoverage`, `RouteCoverage`, `RowCoverage`, `SampleCoverage`,
`SecantCoverage`, `SegmentCoverage`, `SignedCoverage`, `SpacingCoverage`, `TipCoverage`,
`ContactCoverageTest`) onto `Renorm.InfiniteReturns`, `coreExceptional`, and `gridGap`:

1. `residue_route_row_secant_spacing_null`: zero-area elimination of `Susceptibility.condition`,
   `Contacts.Route.coverage`, `CenterCount.coverage`, `Rigidity.secant_coverage`, and
   `ReturnRatio.{coverage, frequent}`.
2. `coreExceptional_residue_row_spacing_route_secant_obstructions`: simultaneous pointwise
   `¬ Susceptibility.condition`, `CenterCount.obstruction`, `ReturnRatio.obstruction`,
   derived `Rigidity.secantLevel` exclusion, and derived `Contacts.Route.Walk` obstruction
   on `coreExceptional`.
3. `coreExceptional_real_radical_segment_signed_obstructions`: simultaneous real-slice
   `Segment.Radical.obstruction`, `Segment.failure`, and `Segment.signed_failure` on
   `coreExceptional`.
4. `coreExceptional_sample_and_contactTest_universal_alternatives`: universal
   `Contacts.sample_alternative` and `Contacts.low_alternative` on `coreExceptional ∩ InfiniteReturns`.
5. `tip_neighborhood_coreExceptional_obstruction`: in a neighborhood of `-2`, every
   `c ∈ coreExceptional` has eventually `HasLevel c (n + 1) → ∃ i < n, ‖critical i c‖ < δ`.
6. `neighborhoods_moderate_null_and_gap_reduction`: `Neighborhoods.moderate_null` and
   `Neighborhoods.gap_of_blocks` reduction to `Tendsto gridGap atTop (𝓝 0)`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferCoverageFamilyCompletionBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Landing
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Susceptibility
open MandelbrotArea.Periods.CenterCount
open MandelbrotArea.Periods.ReturnRatio
open MandelbrotArea.Rigidity
open MandelbrotArea.Rigidity.Segment

/-- **Zero-area elimination of `Residue` (`Susceptibility.condition`), `Route`, `Row` (`CenterCount`), `Secant`, and `Spacing` (`ReturnRatio`) coverage loci:** -/
public theorem residue_route_row_secant_spacing_null :
    volume {c : ℂ |
      Susceptibility.condition c ∨
      (c ∉ attracting ∧ ∃ (m : ℕ) (A : ℝ), 0 < A ∧ ∃ᶠ n in atTop, ∃ D : ℝ, 0 < D ∧
        Contacts.Route.reach * D ≤ 2 ∧ ∃ z, Contacts.Route.Walk n D m c z ∧ Rigidity.phaseValue c n z ≤ A) ∨
      (∃ r : ℝ, 0 < r ∧ ∃ᶠ n in atTop, ∃ b : ↑centers, index b = n ∧ ¬ CenterCount.Rich b.val (r * dist c b.val)) ∨
      (∃ K η δ : ℝ, 0 < δ ∧ 0 < η ∧ ∃ᶠ n : ℕ in atTop, Rigidity.secantLevel c n K η δ) ∨
      (∃ (B : ℕ → ↑centers) (K : ℝ), Injective B ∧ 0 < K ∧ ∀ j : ℕ, ∃ k, ReturnRatio.Free c (B j) k (K * ((j : ℝ) + 1))) ∨
      (∃ K : ℝ, 0 < K ∧ ∃ᶠ n in atTop, ∃ b : ↑centers, index b = n ∧ ∃ k, ReturnRatio.Free c b k K)} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c (hres | ⟨hna, m, A, hA, hrt⟩ | ⟨r, hr, hrow⟩ | ⟨K, η, δ, hδ, hη, hsec⟩ | ⟨B, K, hinj, hK, hsp⟩ | ⟨K, hK, hspf⟩)
  · exact (Susceptibility.coverage_iff c).mpr hres
  · exact Contacts.Route.coverage m hA hna hrt
  · exact CenterCount.coverage hr hrow
  · exact (Rigidity.secant_coverage hδ hη hsec).2
  · exact ReturnRatio.coverage hinj hK hsp
  · exact ReturnRatio.frequent hK hspf

/-- **Simultaneous pointwise `Residue`, `Row`, `Spacing`, `Secant`, and `Route` obstructions on `coreExceptional`:** -/
public theorem coreExceptional_residue_row_spacing_route_secant_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) :
    ¬ Susceptibility.condition c ∧
    (∀ {r : ℝ}, 0 < r → ∀ᶠ n in atTop, ∀ b : ↑centers, index b = n → CenterCount.Rich b.val (r * dist c b.val)) ∧
    (∀ {r : ℝ}, 0 < r → ∀ᶠ n in atTop, ∀ b : ↑centers, index b = n → ∀ k : ℕ,
      ∃ z, ReturnRatio.Target n k z ∧ dist z b.val < r * dist c b.val) ∧
    (∀ {K η δ : ℝ}, 0 < δ → 0 < η → ∀ᶠ n : ℕ in atTop, ¬ Rigidity.secantLevel c n K η δ) ∧
    (c ∉ attracting → ∀ (m : ℕ) {A : ℝ}, 0 < A → ∀ᶠ n in atTop, ∀ D : ℝ, 0 < D →
      Contacts.Route.reach * D ≤ 2 → ∀ z, Contacts.Route.Walk n D m c z → A < Rigidity.phaseValue c n z) := by
  refine ⟨fun h => hc.2.2.2.2.2.2 ((Susceptibility.coverage_iff c).mpr h),
    fun hr => CenterCount.obstruction hr hc.2.2.2.2.2.2,
    fun hr => ReturnRatio.obstruction hc.2.2.2.2.2.2 hr,
    fun hδ hη => not_frequently.mp fun h => hc.2.2.2.2.2.2 (Rigidity.secant_coverage hδ hη h).2,
    fun hna m {A} hA => ?_⟩
  have hnot : ¬ (∃ᶠ n in atTop, ∃ D : ℝ, 0 < D ∧ Contacts.Route.reach * D ≤ 2 ∧
      ∃ z, Contacts.Route.Walk n D m c z ∧ Rigidity.phaseValue c n z ≤ A) :=
    fun h => hc.2.2.2.2.2.2 (Contacts.Route.coverage m hA hna h)
  filter_upwards [not_frequently.mp hnot] with n hn D hD hreach z hwalk
  exact lt_of_not_ge fun hle => hn ⟨D, hD, hreach, z, hwalk, hle⟩

/-- **Simultaneous real-slice `Radical`, `Segment`, and `Signed` obstructions on `coreExceptional`:** -/
public theorem coreExceptional_real_radical_segment_signed_obstructions
    {d : ℝ} (hd : (d : ℂ) ∈ coreExceptional) :
    (∀ᶠ q in atTop, ∀ w : Row d q, ∃ m, iteratedDeriv m (Segment.Radical.adjusted w.record.root q) 0 < 0) ∧
    (∀ K : ℝ, ∀ᶠ q : ℕ in atTop, ∀ w : Row d q, ∃ t ∈ Ioo d w.record.root,
      K < 2 * (w.record.root - d) * Segment.rate q (q - 1) t ∨
      (0 < 1 - Segment.v q (q - 1) t ∧ K * (1 - Segment.v q (q - 1) t) < (w.record.root - d) * Segment.transfer q (q - 1) t)) ∧
    (∀ K : ℝ, ∀ᶠ q in atTop, ∀ w : Row d q, ∃ t ∈ Ioo d w.record.root,
      (w.record.root - d) * Segment.priceSum q (q - 1) t < -K ∨
      (0 < Segment.D q (q - 1) t * Segment.prefixD q (q - 1) t ∧
        (w.record.root - d) * Segment.remainder q (q - 1) t < -2 * K)) :=
  ⟨Segment.Radical.obstruction hd.2.2.2.2.2.2,
   fun K => Segment.failure hd.2.2.2.2.2.2 K,
   fun K => Segment.signed_failure hd.2.2.2.2.2.2 K⟩

/-- **Universal `Contacts.sample_alternative` and `Contacts.low_alternative` on `coreExceptional ∩ InfiniteReturns`:** -/
public theorem coreExceptional_sample_and_contactTest_universal_alternatives :
    (∃ κ β L A D : ℝ, 0 < κ ∧ 0 < β ∧ 0 < L ∧ 0 < A ∧ 1 ≤ D ∧
      ∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c →
        (∀ δ : ℝ, 0 < δ → ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ Renorm.Contraction.Carve.Sample c i κ β L ∧ ‖dyn c (i + 1)‖ ≤ A) ∧
        ∀ᶠ i : ℕ in atTop, Renorm.Contraction.Carve.Sample c i κ β L → ‖dyn c (i + 1)‖ ≤ A →
          Contacts.proximity c (i - 1) * Renorm.Contraction.Carve.mass c i κ β ^ 5 < (D + 1) * Contacts.proximity c i) ∧
    (∀ {δ : ℝ}, 0 < δ → ∃ A K : ℝ, 1 ≤ A ∧ 1 ≤ K ∧ ∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c →
      (∃ᶠ n in atTop, Low c A n) ∧
      ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, period H = n → Contacts.Gap c H δ →
        ∃ i < n - 1, ‖critical i c‖ < K * ‖critical (n - 1) c‖) := by
  constructor
  · obtain ⟨κ, β, L, A, D, hκ, hβ, hL, hA, hD, halt⟩ := Contacts.sample_alternative
    refine ⟨κ, β, L, A, D, hκ, hβ, hL, hA, hD, fun hc hinf => ?_⟩
    obtain ⟨hfreq, hdisj⟩ := halt _ hinf
    exact ⟨hfreq, hdisj.resolve_left hc.2.2.2.2.2.2⟩
  · intro δ hδ
    obtain ⟨A, K, hA, hK, halt⟩ := Contacts.low_alternative hδ
    refine ⟨A, K, hA, hK, fun hc hinf => ?_⟩
    obtain ⟨hlow, hdisj⟩ := halt _ hinf
    exact ⟨hlow, hdisj.resolve_left hc.2.2.2.2.2.2⟩

/-- **Tip-neighborhood `coreExceptional` obstruction near `-2`:** -/
public theorem tip_neighborhood_coreExceptional_obstruction {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ᶠ c in 𝓝 (-2 : ℂ), c ∈ coreExceptional →
      ∀ᶠ n in atTop, n ≥ N → HasLevel c (n + 1) → ∃ i < n, ‖critical i c‖ < δ := by
  obtain ⟨N, hnear⟩ := Renorm.Tip.obstruction hδ
  refine ⟨N, hnear.mono fun c hc hcore => ?_⟩
  have hnc : ∀ᶠ n in atTop, ¬ Renorm.Expansion.Close c n :=
    not_frequently.mp fun h => hcore.2.2.2.2.2.2 (Renorm.Expansion.frequent h)
  filter_upwards [hnc] with n hnot hn hlev
  exact hc hcore.1 n hn hlev hnot

/-- **`Neighborhoods.moderate_null` and `Neighborhoods.gap_of_blocks` reduction to `Tendsto gridGap atTop (𝓝 0)`:** -/
public theorem neighborhoods_moderate_null_and_gap_reduction (W : Neighborhoods) :
    volume {c | W.Moderate c} = 0 ∧
    ∀ I : Set ℂ, volume (exceptional \ I) = 0 → (∀ c ∈ I, W.Moderate c) →
      Tendsto gridGap atTop (𝓝 0) :=
  ⟨W.moderate_null, fun I hred hest => W.gap_of_blocks I hred hest⟩

end
end MandelbrotArea.Periods.QuadTransferCoverageFamilyCompletionBridge
