module

public import MandelbrotArea.QuadTransferRimReturnRescaleGapBridge
public import MandelbrotArea.RimReturnGapPairs
public import MandelbrotArea.SurgeryApproachCoverage
public import MandelbrotArea.SurgeryBarrierCoverage
public import MandelbrotArea.SurgeryBlocksCoverage
public import MandelbrotArea.SurgeryCascadeCoverage
public import MandelbrotArea.SurgeryCircuitCoverage
public import MandelbrotArea.SurgeryCompanionCoverage
public import MandelbrotArea.SurgeryCrowdCoverage
public import MandelbrotArea.SurgeryFiniteSheetCoverage

/-!
# Pass 109: Direct `PersistentPairs` Nullity Equivalence & Eightfold `Surgery*Coverage` Bridge

Formalizes the exact unconditional reduction of `volume {c : ℂ | Renorm.InfiniteReturns c} = 0`
to `FullPull.PersistentPairs` via `RimReturnGapPairs`, and bridges all eight prebuilt
`Surgery*Coverage` modules (`Approach`, `Barrier`, `Blocks`, `Cascade`, `Circuit`,
`Companion`, `Crowd`, `FiniteSheet`) onto `Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_null_iff_persistentPairs_null`: unconditional equivalence
   `volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔ volume {c : ℂ | Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c} = 0`,
   together with `coreExceptional ∩ InfiniteReturns ⊆ PersistentPairs` and uniform `Slow ∧ Both`
   pair constants from `RimReturnGapPairs.uniform_pairs`.
2. `surgery_approach_barrier_circuit_companion_null`: zero-area elimination inside
   `ℂ \ attracting` of `Surgery.Approach.{coverage, successive}`, `Surgery.Barrier.coverage`,
   `Surgery.Circuit.radial_coverage`, and `Surgery.Companion.coverage`.
3. `surgery_blocks_cascade_crowd_finiteSheet_null`: zero-area elimination inside
   `exceptional \ attracting` of `Surgery.Blocks.coverage`, `Surgery.Cascade.coverage`,
   `Surgery.Crowd.coverage`, and `Surgery.FiniteSheet.coverage`.
4. `coreExceptional_surgery_approach_barrier_circuit_companion_obstructions`: simultaneous
   pointwise `Approach`, `Barrier.obstruction`, `Circuit.radial_obstruction`, and
   `Companion.obstruction` on `coreExceptional \ attracting`.
5. `coreExceptional_surgery_blocks_cascade_finiteSheet_obstructions`: simultaneous pointwise
   `Blocks.obstruction`, `Cascade.obstruction`, and `FiniteSheet.obstruction` on `coreExceptional`.
6. `coreExceptional_surgery_crowd_universal_unbounded_windows`: universal `C ≥ 1` from
   `Surgery.Crowd.alternative` forcing unbounded `Crowd.window` cardinality on
   `coreExceptional ∩ InfiniteReturns`, paired with `Crowd.obstruction` for every `C' ≥ 1`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferPersistentPairsSurgeryEightfoldBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Landing
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Susceptibility

/-- **Unconditional reduction of `volume {c | InfiniteReturns c} = 0` to `FullPull.PersistentPairs`:** -/
public theorem infiniteReturns_null_iff_persistentPairs_null :
    (volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c} = 0) ∧
    (∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c → FullPull.PersistentPairs c) ∧
    (∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
      ∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c →
        ∀ (N : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
          ∃ n z, 0 < n ∧ ‖z‖ < δ ∧ Ramified.Slow c z n A B ∧ Ramified.Landing.Both c z n N ε) := by
  refine ⟨⟨fun h => measure_mono_null (fun _ hc => hc.1) h, fun hpp => ?_⟩,
    fun hc hinf => FullPull.Gap.pairs hinf hc.2.2.2.2.2.2, ?_⟩
  · refine measure_mono_null (t := {c : ℂ | Renorm.InfiniteReturns c ∧ FullPull.PersistentPairs c} ∪ {c : ℂ | Ample c}) ?_
      (measure_union_null hpp Renorm.Landing.all_ample_null)
    intro c hinf
    by_cases hp : FullPull.PersistentPairs c
    · exact Or.inl ⟨hinf, hp⟩
    · exact Or.inr (FullPull.Gap.coverage_of_no_pairs hinf hp)
  · obtain ⟨A, B, hA, hB, hunif⟩ := FullPull.Gap.uniform_pairs
    exact ⟨A, B, hA, hB, fun hc hinf => hunif _ hinf hc.2.2.2.2.2.2⟩

/-- **Zero-area elimination inside `ℂ \ attracting` of `Surgery.{Approach, Barrier, Circuit, Companion}` coverage loci:** -/
public theorem surgery_approach_barrier_circuit_companion_null :
    volume {c : ℂ | c ∉ attracting ∧
      ((∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ I : Finset (↑components), I.card = n ∧
          ∀ G ∈ I, Approach.Encounter c G (K * n)) ∨
       (∃ (K : ℝ) (U : ℕ → ↑components), 0 < K ∧ Injective U ∧
          ∀ j, Approach.Encounter c (U j) (K * ((j : ℝ) + 1))) ∨
       (∃ t B : ℝ, 0 < t ∧ 0 < B ∧ ∃ᶠ n : ℕ in atTop, ‖dyn c n‖ < B ∧
          2 * Barrier.total c n B < t * Real.log (B / ‖dyn c n‖)) ∨
       (∃ (C B : ℝ) (m : ℕ), 1 ≤ C ∧ 1 ≤ B ∧ ∃ᶠ n in atTop, Low c C n ∧
          Cluster.mass n (Barrier.roots c n B) ≤ m ∧
          (12 * Circuit.scale m n) ^ m * ‖dyn c n‖ < B) ∨
       (∃ C A B : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ 0 ≤ B ∧ ∃ᶠ n in atTop, Low c C n ∧
          ∃ H : ↑components, Cluster.Nearest c n H ∧ ∃ R, dist c (central H).val ≤ R ∧
            Companion.atScale c C n H R A B))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c ⟨hna, hdisj⟩
  rcases hdisj with ⟨K, hK, hcov⟩ | ⟨K, U, hK, hinj, hsucc⟩ | ⟨t, B, ht, hB, hbar⟩ | ⟨C, B, m, hC, hB, hcirc⟩ | ⟨C, A, B, hC, hA, hB, hcomp⟩
  · exact Approach.coverage hna hK hcov
  · exact Approach.successive hna hK hinj hsucc
  · exact Barrier.coverage hna ht hB hbar
  · exact Circuit.radial_coverage hna hC hB hcirc
  · exact Companion.coverage hna hC hA hB hcomp

/-- **Zero-area elimination inside `exceptional \ attracting` of `Surgery.{Blocks, Cascade, Crowd, FiniteSheet}` coverage loci:** -/
public theorem surgery_blocks_cascade_crowd_finiteSheet_null :
    volume {c : ℂ | c ∈ exceptional ∧ c ∉ attracting ∧
      ((∃ (δ A B K : ℝ) (ℓ q : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 0 < A ∧ 1 ≤ B ∧ 1 ≤ K ∧ 0 < ℓ ∧
          ∃ᶠ i in atTop, ∃ (H : ↑components) (m : ℕ), period H = i ∧ Low c A (i + m) ∧
            OneBranch.Stage c H m δ ∧ OneBranch.Comparable c H m δ K q ∧ FiniteSheet.Shield c H (m / ℓ) B) ∨
       (∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
          Cluster.Nearest c p H ∧ m < p ∧ Low c A (p + m) ∧ Younger.Only c H δ m) ∨
       (∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components,
          Crowd.Selected c n H ∧ (Crowd.window c C n H).card ≤ m) ∨
       (∃ (A B δ : ℝ) (q : ℕ), 1 ≤ A ∧ 1 ≤ B ∧ 0 < δ ∧ δ ≤ 1 ∧
          ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧ Low c A (p + m) ∧
            FiniteSheet.Shield c H m B ∧ FiniteSheet.Cloud c H m δ q))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c ⟨hexc, hna, hdisj⟩
  rcases hdisj with ⟨δ, A, B, K, ℓ, q, hδ0, hδ1, hA, hB, hK, hℓ, hblk⟩ | ⟨A, δ, hA, hδ, hcas⟩ | ⟨C, m, hC, hcrd⟩ | ⟨A, B, δ, q, hA, hB, hδ0, hδ1, hfs⟩
  · exact Blocks.coverage hexc hδ0 hδ1 hA hB hK hℓ q hblk
  · exact Cascade.coverage hexc hA hδ hcas
  · exact Crowd.coverage hna hC hcrd
  · exact FiniteSheet.coverage hexc hA hB hδ0 hδ1 q hfs

/-- **Simultaneous pointwise `Approach`, `Barrier`, `Circuit`, and `Companion` obstructions on `coreExceptional \ attracting`:** -/
public theorem coreExceptional_surgery_approach_barrier_circuit_companion_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) (hna : c ∉ attracting) :
    (∀ {K : ℝ}, 0 < K →
      (∃ᶠ n : ℕ in atTop, ∀ I : Finset (↑components), I.card = n →
        ∃ G ∈ I, ¬ Approach.Encounter c G (K * n)) ∧
      ∀ {U : ℕ → ↑components}, Injective U → ∃ j, ¬ Approach.Encounter c (U j) (K * ((j : ℝ) + 1))) ∧
    (∀ {t B : ℝ}, 0 < t → 0 < B → ∀ᶠ n : ℕ in atTop, ‖dyn c n‖ < B →
      t * Real.log (B / ‖dyn c n‖) ≤ 2 * Barrier.total c n B) ∧
    (∀ {C B : ℝ}, 1 ≤ C → 1 ≤ B → ∀ m : ℕ, ∀ᶠ n in atTop, Low c C n →
      Cluster.mass n (Barrier.roots c n B) ≤ m → B ≤ (12 * Circuit.scale m n) ^ m * ‖dyn c n‖) ∧
    (∀ {C A B : ℝ}, 1 ≤ C → 1 ≤ A → 0 ≤ B → ∀ᶠ n in atTop, Low c C n →
      ∀ H : ↑components, Cluster.Nearest c n H → ∀ R, dist c (central H).val ≤ R →
        ¬ Companion.atScale c C n H R A B) := by
  refine ⟨fun {K} hK => ⟨?_, ?_⟩,
    fun ht hB => Barrier.obstruction hna hc.2.2.2.2.2.2 ht hB,
    fun hC hB m => Circuit.radial_obstruction hna hc.2.2.2.2.2.2 hC hB m,
    fun hC hA hB => Companion.obstruction hna hC hA hB hc.2.2.2.2.2.2⟩
  · have hnot : ¬ (∀ᶠ n : ℕ in atTop, ∃ I : Finset (↑components), I.card = n ∧
        ∀ G ∈ I, Approach.Encounter c G (K * n)) :=
      fun h => hc.2.2.2.2.2.2 (Approach.coverage hna hK h)
    refine (not_eventually.mp hnot).mono fun n hn I hcard => ?_
    by_contra hall
    push Not at hall
    exact hn ⟨I, hcard, hall⟩
  · intro U hinj
    by_contra hall
    push Not at hall
    exact hc.2.2.2.2.2.2 (Approach.successive hna hK hinj hall)

/-- **Simultaneous pointwise `Blocks`, `Cascade`, and `FiniteSheet` obstructions on `coreExceptional`:** -/
public theorem coreExceptional_surgery_blocks_cascade_finiteSheet_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) :
    (∀ {δ A B K : ℝ} {ℓ : ℕ}, 0 < δ → δ ≤ 1 → 1 ≤ A → 1 ≤ B → 1 ≤ K → 0 < ℓ → ∀ q : ℕ,
      ∀ᶠ i in atTop, ∀ (H : ↑components) (m : ℕ), period H = i →
        Low c A (i + m) → OneBranch.Stage c H m δ → FiniteSheet.Shield c H (m / ℓ) B →
        ¬ OneBranch.Comparable c H m δ K q) ∧
    (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ → ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Cluster.Nearest c p H → m < p → Low c A (p + m) → ¬ Younger.Only c H δ m) ∧
    (∀ {A B δ : ℝ}, 1 ≤ A → 1 ≤ B → 0 < δ → δ ≤ 1 → ∀ q : ℕ,
      ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
        Low c A (p + m) → FiniteSheet.Shield c H m B → ¬ FiniteSheet.Cloud c H m δ q) :=
  ⟨fun hδ0 hδ1 hA hB hK hℓ q => Blocks.obstruction hc.1 hc.2.2.2.2.2.2 hδ0 hδ1 hA hB hK hℓ q,
   fun hA hδ => Cascade.obstruction hc.1 hc.2.2.2.2.2.2 hA hδ,
   fun hA hB hδ0 hδ1 q => FiniteSheet.obstruction hc.1 hc.2.2.2.2.2.2 hA hB hδ0 hδ1 q⟩

/-- **Universal unbounded `Crowd.window` cardinality on `coreExceptional ∩ InfiniteReturns` and arbitrary `C ≥ 1` on `coreExceptional \ attracting`:** -/
public theorem coreExceptional_surgery_crowd_universal_unbounded_windows :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c →
      (∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Crowd.Selected c n H) ∧
      ∀ m : ℕ, ∀ᶠ n in atTop, Low c C n →
        ∀ H : ↑components, Crowd.Selected c n H → m < (Crowd.window c C n H).card) ∧
    (∀ {c : ℂ}, c ∈ coreExceptional → c ∉ attracting → ∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ,
      ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Crowd.Selected c n H →
        m < (Crowd.window c C n H).card) := by
  constructor
  · obtain ⟨C, hC, halt⟩ := Crowd.alternative
    refine ⟨C, hC, fun hc hinf => ?_⟩
    obtain ⟨hfreq, hdisj⟩ := halt _ hinf
    exact ⟨hfreq, hdisj.resolve_left hc.2.2.2.2.2.2⟩
  · exact fun {_} hc hna {_} hC m => Crowd.obstruction hna hC hc.2.2.2.2.2.2 m

end
end MandelbrotArea.Periods.QuadTransferPersistentPairsSurgeryEightfoldBridge
