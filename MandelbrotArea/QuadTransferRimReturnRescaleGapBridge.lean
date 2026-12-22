module

public import MandelbrotArea.QuadTransferPushFrontierLocalCubicBridge
public import MandelbrotArea.RimReturnCoverage
public import MandelbrotArea.RimReturnEnergyCoverage
public import MandelbrotArea.RimReturnGapLocalCoverage
public import MandelbrotArea.RimReturnGapSignCoverage
public import MandelbrotArea.RimReturnRiccatiCoverage
public import MandelbrotArea.ReturnGapCoverage
public import MandelbrotArea.RescaleCoverage
public import MandelbrotArea.RescaleCircuitCoverage

/-!
# Pass 108: RimReturn, ReturnGap & Rescale Coverage Nullity and `coreExceptional` Obstructions

Bridges all eight prebuilt modules (`RimReturnCoverage`, `RimReturnEnergyCoverage`,
`RimReturnGapLocalCoverage`, `RimReturnGapSignCoverage`, `RimReturnRiccatiCoverage`,
`ReturnGapCoverage`, `RescaleCoverage`, `RescaleCircuitCoverage`) onto
`Renorm.InfiniteReturns` and `coreExceptional`:

1. `returnGap_and_rimReturn_level_trace_ratio_null`: zero-area elimination of the union of
   unconditional `Visits.gap_coverage` and `Visits.gaps_finite` loci together with the
   `InfiniteReturns ∧ ¬PersistentPairs` level-gap, trace-gap, and ratio coverage loci.
2. `exceptional_rimReturn_gapLocal_signCross_rescale_null`: zero-area elimination inside
   `exceptional \ attracting` of `Gap.Local.{coverage, relative_coverage}`,
   `Gap.SignCross.covered`, `Rescaling.coverage`, and `Rescaling.Span.Circuit.coverage`.
3. `coreExceptional_rimReturn_failure_cases_and_real_energy_riccati_obstructions`:
   `FullPull.failure_cases` (`PersistentPairs ∨ Missing`) on `coreExceptional ∩ InfiniteReturns`,
   plus real-slice `Segment.Inverse.{moment_failure, test_failure}` on `coreExceptional`.
4. `coreExceptional_rimReturn_gapLocal_and_signCross_obstructions`: simultaneous
   `Gap.Local.relative` and `Gap.SignCross.descent` on `coreExceptional \ attracting`.
5. `coreExceptional_rescale_records_grouping_and_circuit_exclusion`: universal `A ≥ 1`
   from `Rescaling.records` forcing `Grouped (region ...)` on `coreExceptional ∩ InfiniteReturns`,
   paired with uniform `B ≥ 1` from `Rescaling.Span.Circuit.excluded` forcing zero-free
   `Envelope.solid S` on `coreExceptional \ attracting`.
6. `coreExceptional_returnGap_obstructions`: pointwise `gap_coverage` and `gaps_finite`
   obstructions on `coreExceptional`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferRimReturnRescaleGapBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Renorm.Landing
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.Visits.Rescaling
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Susceptibility
open MandelbrotArea.Rigidity
open MandelbrotArea.Rigidity.Segment
open MandelbrotArea.Schottky

/-- **Zero-area elimination of `ReturnGap` (`gap_coverage`, `gaps_finite`) and `RimReturn` (`level_gap`, `trace_gap`, `ratio`) loci:** -/
public theorem returnGap_and_rimReturn_level_trace_ratio_null :
    volume {c : ℂ |
      (∃ L B : ℝ, 0 < L ∧ ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧
        ∃ j < period H - 1, returnSize H j ≤ B ∧ ∃ R, 0 < R ∧ dist c (central H).val ≤ L * R ∧
          Schottky.clear (central H).val R (period H - 1)) ∨
      (∃ L B : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∃ I : Finset ↑components, I.card = n ∧
        ∀ H ∈ I, ∃ j < period H - 1, returnSize H j ≤ B ∧
          ∃ R, 0 < R ∧ dist c (central H).val ^ 2 ≤ L * n * R ^ 2 ∧
            Schottky.clear (central H).val R (period H - 1)) ∨
      (Renorm.InfiniteReturns c ∧ ¬ FullPull.PersistentPairs c ∧
        ((∃ A B C ε : ℝ, 1 < A ∧ A < B ∧ 0 < ε ∧
            ∀ δ : ℝ, 0 < δ → ∃ n U V R, Level c (n + 1) U V ∧
              IsGreatest (norm '' filled ((quad c)^[n + 1]) U) R ∧ R < δ ∧
              ∀ i > 0, ¬ FullPull.Crossing c (filled ((quad c)^[n + 1]) U) (n + 1) i R A B C ε) ∨
         (∃ (A B C ε κ : ℝ) (N : ℕ), 1 < A ∧ A < B ∧ 0 < ε ∧ 0 < κ ∧
            ∀ δ : ℝ, 0 < δ → ∃ R m S, 0 < R ∧ R < δ ∧ Renorm.Contraction.Wide c R κ m S ∧
              ¬ FullPull.Cascade c S A B C ε N m R) ∨
         (∃ B K : ℝ, 1 < B ∧ 0 < K ∧
            ∀ δ : ℝ, 0 < δ → ∃ k q, k < q ∧ Ramified.Landing.size c q < δ ∧
              Ramified.Landing.size c k ≤ B * Ramified.Landing.size c q ∧
              (∀ j, k < j → j < q → B * Ramified.Landing.size c q ≤ Ramified.Landing.size c j) ∧
              ‖dyn c q‖ / ‖dyn c k‖ ≤ K)))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c (⟨L, B, hL, hgap⟩ | ⟨L, B, hL, hfin⟩ | ⟨hinf, hnp, hrim⟩)
  · exact Visits.gap_coverage hL hgap
  · exact Visits.gaps_finite hL hfin
  · rcases hrim with ⟨A, B, C, ε, hA, hAB, hε, hlev⟩ | ⟨A, B, C, ε, κ, N, hA, hAB, hε, hκ, htr⟩ | ⟨B, K, hB, hK, hrat⟩
    · exact FullPull.coverage_of_level_gap hinf hnp hA hAB C hε hlev
    · exact FullPull.coverage_of_trace_gap hinf hnp hA hAB C hε hκ N htr
    · exact FullPull.coverage_of_ratio hinf hnp hB hK hrat

/-- **Zero-area elimination inside `exceptional \ attracting` of `Gap.Local`, `Gap.SignCross`, `Rescaling`, and `Rescaling.Span.Circuit` coverage loci:** -/
public theorem exceptional_rimReturn_gapLocal_signCross_rescale_null :
    volume {c : ℂ | c ∈ exceptional ∧ c ∉ attracting ∧
      ((∃ A B ε : ℝ, 1 ≤ A ∧ 0 < B ∧ 0 < ε ∧
          ∀ K : ℝ, 1 ≤ K → ∃ᶠ n in atTop,
            ‖dyn c (n + 1)‖ ≤ B ∧ FullPull.Gap.Local.Scaled c (n + 1) A K ∧ ε ≤ Contacts.gain c n) ∨
       (∃ A ε R : ℝ, 1 ≤ A ∧ 0 < ε ∧ 0 < R ∧
          ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
            ‖dyn c (n + 1)‖ ≤ δ ∧ ε ≤ Contacts.gain c n ∧
              ∀ i < n + 1, dist (critical i c) (critical (n + 1) c) ≤ R * ‖critical n c‖ ^ 2 →
                ‖dyn c (n + 1)‖ ≤ A * ‖dyn c i‖) ∨
       (∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧
          ∃ᶠ k in atTop, ∃ n i L R η Y a,
            FullPull.Gap.Guided c n k L η ∧ FullPull.Gap.SignCross.Mark c (Y c) k L A ∧
            FullPull.Gap.Coupled.Apart c R i Y ∧ clear c R k ∧
            Schottky.Pull c R k Y ∧ 0 < R ∧ (1 + δ) * dist a c ≤ R ∧
            i < k ∧ critical (i + 1) a = (quad a)^[i + 1] (Y a)) ∨
       (∃ (δ ε B A : ℝ) (q k : ℕ), 0 < δ ∧ 0 < ε ∧ 144 ≤ B ∧ 0 < A ∧
          ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧ Contacts.Gap c H δ ∧
            ‖dyn c (period H)‖ ≤ A ∧
            ¬ Contacts.Folds.Grouped (Rescaling.region c H δ B k) (ε * dist c (central H).val) q) ∨
       (∃ L A : ℝ, 1 ≤ L ∧ 1 ≤ A ∧
          ∀ B : ℝ, 1 ≤ B → ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ Contacts.Deep c n B ∧
            ∃ (D : ℝ) (S : Set ℂ), 0 < D ∧ IsCompact S ∧ IsPreconnected S ∧
              c ∈ S ∧ S ⊆ closedBall c (L * D) ∧ (∀ y ∈ S, clear y (8 * D) (n + 1)) ∧
              ∃ x ∈ Envelope.solid S, ∃ i ≤ n, critical i x = 0))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c ⟨hexc, hna, hdisj⟩
  rcases hdisj with ⟨A, B, ε, hA, hB, hε, hloc⟩ | ⟨A, ε, R, hA, hε, hR, hrel⟩ | ⟨A, δ, hA, hδ, hsgn⟩ | ⟨δ, ε, B, A, q, k, hδ, hε, hB, hA, hresc⟩ | ⟨L, A, hL, hA, hcirc⟩
  · exact FullPull.Gap.Local.coverage hexc hA hB hε hloc
  · exact FullPull.Gap.Local.relative_coverage hexc hA hε hR hrel
  · exact FullPull.Gap.SignCross.covered hna hA hδ hsgn
  · exact Rescaling.coverage hna hδ hε hB hA q k hresc
  · exact Rescaling.Span.Circuit.coverage hna hL hA hcirc

/-- **`RimReturn` failure-case dichotomy on `coreExceptional ∩ InfiniteReturns` and real-slice `Moment`/`Riccati` obstructions on `coreExceptional`:** -/
public theorem coreExceptional_rimReturn_failure_cases_and_real_energy_riccati_obstructions :
    (∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c →
      FullPull.PersistentPairs c ∨ FullPull.Missing c) ∧
    (∀ {d : ℝ}, (d : ℂ) ∈ coreExceptional → ∀ {K L A : ℝ}, 0 ≤ K → 0 ≤ L → 0 < A →
      (∀ᶠ q in atTop, ∀ w : Row d q, ∀ b ∈ Ico d w.record.root,
        w.record.root - d ≤ A * (w.record.root - b) → ∃ t ∈ Ioo b w.record.root,
          L < (w.record.root - b) * Segment.D q (q - 1) t ^ 2 * Segment.Inverse.H q (q - 1) t ∧
          K * Segment.D q (q - 1) t ^ 2 * Segment.Inverse.H q (q - 1) t ^ 2 < -2 * Segment.Inverse.E q (q - 1) t ∧
          K * |Segment.D q (q - 1) t| ^ 3 * Segment.Inverse.H q (q - 1) t ^ 2 < Segment.Inverse.energy q (q - 1) t) ∧
      (∀ᶠ q in atTop, ∀ w : Row d q, ∀ b ∈ Ico d w.record.root,
        w.record.root - d ≤ A * (w.record.root - b) → ∃ t ∈ Ioo b w.record.root,
          L < (w.record.root - b) * Segment.D q (q - 1) t ^ 2 * Segment.Inverse.H q (q - 1) t ∧
          K * Segment.D q (q - 1) t ^ 2 * Segment.Inverse.H q (q - 1) t ^ 2 < -2 * Segment.Inverse.E q (q - 1) t)) :=
  ⟨fun hc hinf => FullPull.failure_cases hinf hc.2.2.2.2.2.2,
   fun {_} hd {_ _ _} hK hL hA =>
     ⟨Segment.Inverse.moment_failure hd.2.2.2.2.2.2 hK hL hA,
      Segment.Inverse.test_failure hd.2.2.2.2.2.2 hK hL hA⟩⟩

/-- **Simultaneous `Gap.Local.relative` and `Gap.SignCross.descent` obstructions on `coreExceptional \ attracting`:** -/
public theorem coreExceptional_rimReturn_gapLocal_and_signCross_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) (hna : c ∉ attracting) :
    (∀ {A ε R : ℝ}, 1 ≤ A → 0 < ε → 0 < R →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        ‖dyn c (n + 1)‖ ≤ δ → ε ≤ Contacts.gain c n →
          ∃ i < n + 1, A * ‖dyn c i‖ < ‖dyn c (n + 1)‖ ∧
            dist (critical i c) (critical (n + 1) c) ≤ R * ‖critical n c‖ ^ 2) ∧
    (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ →
      ∀ᶠ k in atTop, ∀ {n i : ℕ} {L R η : ℝ} {Y : ℂ → ℂ} {a : ℂ},
        FullPull.Gap.Guided c n k L η → FullPull.Gap.SignCross.Mark c (Y c) k L A →
        clear c R k → Schottky.Pull c R k Y →
        0 < R → (1 + δ) * dist a c ≤ R → i < k →
        critical (i + 1) a = (quad a)^[i + 1] (Y a) →
        ∃ x ∈ ball c R, critical i x = (quad x)^[i] (Y x)) :=
  ⟨fun hA hε hR => FullPull.Gap.Local.relative hc.1 hc.2.2.2.2.2.2 hA hε hR,
   fun hA hδ => FullPull.Gap.SignCross.descent hna hc.2.2.2.2.2.2 hA hδ⟩

/-- **Universal `Rescaling.records` grouping on `coreExceptional ∩ InfiniteReturns` and uniform `Rescaling.Span.Circuit.excluded` on `coreExceptional \ attracting`:** -/
public theorem coreExceptional_rescale_records_grouping_and_circuit_exclusion :
    (∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c →
      (∃ᶠ n in atTop, Low c A n) ∧
      ∀ δ ε B : ℝ, 0 < δ → 0 < ε → 144 ≤ B → ∀ q k : ℕ,
        ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, period H = n → Contacts.Gap c H δ →
          Contacts.Folds.Grouped (Rescaling.region c H δ B k) (ε * dist c (central H).val) q) ∧
    (∀ {L A : ℝ}, 1 ≤ L → 1 ≤ A →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ coreExceptional → c ∉ attracting →
        ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → Contacts.Deep c n B →
        ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsCompact S → IsPreconnected S →
          c ∈ S → S ⊆ closedBall c (L * D) → (∀ y ∈ S, clear y (8 * D) (n + 1)) →
          ∀ x ∈ Envelope.solid S, ∀ i ≤ n, critical i x ≠ 0) := by
  constructor
  · obtain ⟨A, hA, hrec⟩ := Rescaling.records
    refine ⟨A, hA, fun hc hinf => ?_⟩
    obtain ⟨hlow, hdisj⟩ := hrec _ hinf
    exact ⟨hlow, hdisj.resolve_left hc.2.2.2.2.2.2⟩
  · intro L A hL hA
    obtain ⟨B, hB, hexcl⟩ := Rescaling.Span.Circuit.excluded hL hA
    exact ⟨B, hB, fun hc hna => hexcl hna hc.2.2.2.2.2.2⟩

/-- **Pointwise `ReturnGap` obstructions on `coreExceptional` (`gap_coverage` and `gaps_finite`):** -/
public theorem coreExceptional_returnGap_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) {L B : ℝ} (hL : 0 < L) :
    (∀ᶠ n in atTop, ∀ H : ↑components, n ≤ period H → ∀ j < period H - 1,
      returnSize H j ≤ B → ∀ R, 0 < R → dist c (central H).val ≤ L * R →
        ¬ Schottky.clear (central H).val R (period H - 1)) ∧
    (∃ᶠ n : ℕ in atTop, ∀ I : Finset ↑components, I.card = n →
      ∃ H ∈ I, ∀ j < period H - 1, returnSize H j ≤ B →
        ∀ R, 0 < R → dist c (central H).val ^ 2 ≤ L * n * R ^ 2 →
          ¬ Schottky.clear (central H).val R (period H - 1)) := by
  constructor
  · have hnot : ¬ (∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧ ∃ j < period H - 1,
        returnSize H j ≤ B ∧ ∃ R, 0 < R ∧ dist c (central H).val ≤ L * R ∧
          Schottky.clear (central H).val R (period H - 1)) :=
      fun h => hc.2.2.2.2.2.2 (Visits.gap_coverage hL h)
    filter_upwards [not_frequently.mp hnot] with n hn H hper j hj hret R hR hdist hclr
    exact hn ⟨H, hper, j, hj, hret, R, hR, hdist, hclr⟩
  · have hnot : ¬ (∀ᶠ n : ℕ in atTop, ∃ I : Finset ↑components, I.card = n ∧
        ∀ H ∈ I, ∃ j < period H - 1, returnSize H j ≤ B ∧
          ∃ R, 0 < R ∧ dist c (central H).val ^ 2 ≤ L * n * R ^ 2 ∧
            Schottky.clear (central H).val R (period H - 1)) :=
      fun h => hc.2.2.2.2.2.2 (Visits.gaps_finite hL h)
    refine (not_eventually.mp hnot).mono fun n hn I hcard => ?_
    by_contra hall
    push Not at hall
    exact hn ⟨I, hcard, hall⟩

end
end MandelbrotArea.Periods.QuadTransferRimReturnRescaleGapBridge
