module

public import MandelbrotArea.QuadTransferAdaptiveBandClockClusterBridge
public import MandelbrotArea.PairCoverage
public import MandelbrotArea.PairedCoverage
public import MandelbrotArea.PreimageCoverage
public import MandelbrotArea.RamifiedCoverage
public import MandelbrotArea.NearbyCoverage
public import MandelbrotArea.OriginCoverage
public import MandelbrotArea.PathCoverage
public import MandelbrotArea.PerturbCoverage

/-!
# Pass 114: Pair, Paired, Preimage, Ramified, Nearby, Origin, Path & Perturb Coverage Bridge

Bridges eight prebuilt coverage modules (`PairCoverage`, `PairedCoverage`, `PreimageCoverage`,
`RamifiedCoverage`, `NearbyCoverage`, `OriginCoverage`, `PathCoverage`, `PerturbCoverage`) onto
`Renorm.InfiniteReturns`, `frontier M`, `Landing.influence`, and `coreExceptional`:

1. `ramified_nearby_origin_path_null`: zero-area elimination of `Ramified.coverage`,
   `Expansion.frequent` (`Close`), `Rigidity.Moving.coverage`, and
   `Contacts.Route.{tube_coverage, path_coverage}`.
2. `coreExceptional_real_pair_paired_preimage_obstructions`: simultaneous real-slice
   `Segment.Paid`, `Segment.Distances.failure`, and `Segment.profile_failure` obstructions
   on `coreExceptional`.
3. `coreExceptional_ramified_origin_path_obstructions`: simultaneous pointwise period ceiling
   on `Ramified.Meets`, `Rigidity.Moving.Qualified` phase-value lower bound, and eventual
   exclusion of `Route.Tube` and `Route.Path` on `coreExceptional \ attracting`.
4. `coreExceptional_nearby_close_and_finiteCritical_clear_core_obstruction`: eventual
   `¬ Expansion.Close c n` on `coreExceptional`, plus eventual exclusion of `Clear.Core c n R K`
   whenever `ReturnJet.finiteCritical c` and `c ∉ centers`.
5. `perturbation_model_transfer_frontier_divergence_and_coreExceptional_exclusion`:
   `Perturbation.Model.coverage_of_power` places `A.transform x` in `frontier M` with
   non-summable `Landing.influence`, cofinite center accumulation, and `∉ coreExceptional`.
6. `real_pair_paired_preimage_frontier_divergence`: any real `d` satisfying `pair_coverage`,
   `Distances.{signed, coverage}`, or `profile_coverage` lies in `exceptional ∩ frontier M`
   with divergent `Landing.influence` and `(d : ℂ) ∉ coreExceptional`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferPairRamifiedOriginPerturbBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Landing
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Perturbation
open MandelbrotArea.Rigidity
open MandelbrotArea.Rigidity.Segment

/-- **Zero-area elimination of `Ramified`, `Nearby` (`Close`), `Origin` (`Moving`), and `Path` (`Route`) coverage loci:** -/
public theorem ramified_nearby_origin_path_null :
    volume {c : ℂ |
      (c ∉ attracting ∧ ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ N : ℕ, ∃ H : ↑components, N ≤ period H ∧ Ramified.Meets c H A B) ∨
      (∃ᶠ n in atTop, Renorm.Expansion.Close c n) ∨
      (∃ K : ℝ, 0 < K ∧ ∃ᶠ n : ℕ in atTop, ∃ R g, Rigidity.CentralInverse c n R g ∧ c ≠ g 0 ∧
        Rigidity.Moving.Qualified c (g 0) n R ∧ Rigidity.phaseValue c n (g 0) ≤ K) ∨
      (c ∉ attracting ∧ ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧
        ((∃ᶠ n in atTop, Contacts.Route.Tube c n δ A) ∨
         (∃ᶠ n in atTop, Contacts.Route.Path c n δ A)))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c (⟨hna, A, B, hA, hB, hram⟩ | hcl | ⟨K, hK, horig⟩ | ⟨hna, δ, A, hδ, hA, htube | hpath⟩)
  · exact Ramified.coverage hna hA hB hram
  · exact Renorm.Expansion.frequent hcl
  · exact Rigidity.Moving.coverage hK horig
  · exact Contacts.Route.tube_coverage hδ hA hna htube
  · exact Contacts.Route.path_coverage hδ hA hna hpath

/-- **Simultaneous real-slice `Pair`, `Paired` (`Distances.failure`), and `Preimage` (`profile_failure`) obstructions on `coreExceptional`:** -/
public theorem coreExceptional_real_pair_paired_preimage_obstructions
    {d : ℝ} (hd : (d : ℂ) ∈ coreExceptional) :
    (∀ᶠ q in atTop, ∀ w : Row d q, ∃ t ∈ Ioo d w.record.root, ¬ Segment.Paid q t) ∧
    (∀ {K B : ℝ}, 1 ≤ K → 0 ≤ B → ∀ᶠ q in atTop, ∀ w : Row d q,
      (∃ i < q, K * Segment.Distances.radial q i d < Segment.Distances.radial q i w.record.root) ∨
      B < Segment.Distances.correction q w.record.root d) ∧
    (∀ {k K : ℝ}, 0 ≤ k → 0 ≤ K → ∀ᶠ q in atTop, ∀ w : Row d q, ∃ t ∈ Ioo d w.record.root,
      0 < Segment.change q (q - 1) t ∧
      k * (Segment.D q (q - 1) t * Segment.change q (q - 1) t) ^ 2 +
        K / (w.record.root - d) * Segment.change q (q - 1) t < Segment.bend q (q - 1) t) := by
  refine ⟨?_, fun hK hB => Segment.Distances.failure hd.2.2.2.2.2.2 hK hB,
    fun hk hK => Segment.profile_failure hd.2.2.2.2.2.2 hk hK⟩
  have hnot : ¬ (∃ᶠ q in atTop, ∃ w : Row d q, ∀ t ∈ Ioo d w.record.root, Segment.Paid q t) :=
    fun h => hd.2.2.2.2.2.2 (Segment.pair_coverage h).2
  filter_upwards [not_frequently.mp hnot] with q hq w
  by_contra hall
  push Not at hall
  exact hq ⟨w, hall⟩

/-- **Simultaneous pointwise `Ramified.Meets`, `Origin` (`Moving.Qualified`), and `Route.{Tube, Path}` obstructions on `coreExceptional \ attracting`:** -/
public theorem coreExceptional_ramified_origin_path_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) (hna : c ∉ attracting) :
    (∀ {A B : ℝ}, 0 < A → 1 ≤ B → ∃ N : ℕ, ∀ H : ↑components, N ≤ period H → ¬ Ramified.Meets c H A B) ∧
    (∀ {K : ℝ}, 0 < K → ∀ᶠ n : ℕ in atTop, ∀ R g, Rigidity.CentralInverse c n R g → c ≠ g 0 →
      Rigidity.Moving.Qualified c (g 0) n R → K < Rigidity.phaseValue c n (g 0)) ∧
    (∀ {δ A : ℝ}, 0 < δ → 0 < A → ∀ᶠ n in atTop, ¬ Contacts.Route.Tube c n δ A ∧ ¬ Contacts.Route.Path c n δ A) := by
  refine ⟨fun hA hB => ?_, fun hK => ?_, fun hδ hA => ?_⟩
  · by_contra hall
    push Not at hall
    exact hc.2.2.2.2.2.2 (Ramified.coverage hna hA hB hall)
  · have hnot : ¬ (∃ᶠ n : ℕ in atTop, ∃ R g, Rigidity.CentralInverse c n R g ∧ c ≠ g 0 ∧
        Rigidity.Moving.Qualified c (g 0) n R ∧ Rigidity.phaseValue c n (g 0) ≤ _) :=
      fun h => hc.2.2.2.2.2.2 (Rigidity.Moving.coverage hK h)
    filter_upwards [not_frequently.mp hnot] with n hn R g hci hne hq
    exact lt_of_not_ge fun hle => hn ⟨R, g, hci, hne, hq, hle⟩
  · have h1 : ∀ᶠ n in atTop, ¬ Contacts.Route.Tube c n _ _ :=
      not_frequently.mp fun h => hc.2.2.2.2.2.2 (Contacts.Route.tube_coverage hδ hA hna h)
    have h2 : ∀ᶠ n in atTop, ¬ Contacts.Route.Path c n _ _ :=
      not_frequently.mp fun h => hc.2.2.2.2.2.2 (Contacts.Route.path_coverage hδ hA hna h)
    exact h1.and h2

/-- **Eventual `¬ Expansion.Close c n` on `coreExceptional`, and eventual exclusion of `Clear.Core c n R K` at finite-critical non-center points:** -/
public theorem coreExceptional_nearby_close_and_finiteCritical_clear_core_obstruction
    {c : ℂ} (hc : c ∈ coreExceptional) :
    (∀ᶠ n in atTop, ¬ Renorm.Expansion.Close c n) ∧
    (Periods.ReturnJet.finiteCritical c → c ∉ centers → ∀ {R : ℝ}, 0 < R →
      ∀ᶠ n in atTop, ∀ K, ¬ Renorm.Clear.Core c n R K) := by
  have hnc : ∀ᶠ n in atTop, ¬ Renorm.Expansion.Close c n :=
    not_frequently.mp fun h => hc.2.2.2.2.2.2 (Renorm.Expansion.frequent h)
  refine ⟨hnc, fun hfc hncen R hR => ?_⟩
  obtain ⟨N, hnear⟩ := Renorm.Expansion.near hfc hncen hR
  have hat : ∀ n ≥ N, ∀ K, Renorm.Clear.Core c n R K → Renorm.Expansion.Close c n :=
    hnear.self_of_nhds hc.1
  filter_upwards [hnc, eventually_ge_atTop N] with n hnot hn K hcore
  exact hnot (hat n hn K hcore)

/-- **`Perturbation.Model.coverage_of_power` frontier/kernel divergence and `coreExceptional` exclusion:** -/
public theorem perturbation_model_transfer_frontier_divergence_and_coreExceptional_exclusion
    {H : ↑components} {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} (A : Perturbation.Model H T e) {x : ℂ} (hx : x ∈ closure attracting) (hna : x ∉ attracting)
    {C : ℕ → ↑components} (hi : Injective C) {K δ : ℝ} (hK : 0 < K)
    (hm : δ * (1 + ‖e‖) ≤ 1 - ‖e‖) (ht : ∀ j : ℕ, score x (C j) ≤ K * ((j : ℝ) + 1) ^ δ) :
    A.transform x ∈ frontier M ∧ ¬ Summable (Renorm.Landing.influence (A.transform x)) ∧
    (∀ r : ℝ, 0 < r → ∃ᶠ U : ↑components in cofinite, dist (A.transform x) (central U).val < r) ∧
    A.transform x ∉ coreExceptional := by
  have hamp : Ample (A.transform x) := A.coverage_of_power hx hna hi hK hm ht
  have hdiv : ¬ Summable (Renorm.Landing.influence (A.transform x)) := Renorm.Landing.divergence hamp
  exact ⟨A.is_boundary hx hna, hdiv, fun _ hr => Renorm.Landing.recurrent hdiv hr,
    fun hc => hc.2.2.2.2.2.2 hamp⟩

/-- **Real-slice `Pair`, `Paired`, and `Preimage` coverage implies `frontier M`, divergent `influence`, and `∉ coreExceptional`:** -/
public theorem real_pair_paired_preimage_frontier_divergence {d : ℝ}
    (h : (∃ᶠ q in atTop, ∃ w : Row d q, ∀ t ∈ Ioo d w.record.root, Segment.Paid q t) ∨
         (∃ K B : ℝ, 1 ≤ K ∧ 0 ≤ B ∧ ∃ᶠ q in atTop, ∃ w : Row d q,
            Segment.Distances.RadialBound q w.record.root d K ∧ Segment.Distances.budget q w.record.root d ≤ B) ∨
         (∃ B : ℝ, ∃ᶠ q in atTop, ∃ w : Row d q, Segment.ProfileBudget w B)) :
    (d : ℂ) ∈ exceptional ∧ (d : ℂ) ∈ frontier M ∧ ¬ Summable (Renorm.Landing.influence (d : ℂ)) ∧
    (∀ r : ℝ, 0 < r → ∃ᶠ U : ↑components in cofinite, dist (d : ℂ) (central U).val < r) ∧
    (d : ℂ) ∉ coreExceptional := by
  have hcov : (d : ℂ) ∈ exceptional ∧ Ample (d : ℂ) := by
    rcases h with hp | ⟨K, B, hK, hB, hdist⟩ | ⟨B, hprof⟩
    · exact Segment.pair_coverage hp
    · exact Segment.Distances.coverage hK hB hdist
    · exact Segment.profile_coverage hprof
  obtain ⟨hexc, hamp⟩ := hcov
  have hdiv : ¬ Summable (Renorm.Landing.influence (d : ℂ)) := Renorm.Landing.divergence hamp
  exact ⟨hexc, Renorm.Landing.ample_boundary hamp, hdiv,
    fun _ hr => Renorm.Landing.recurrent hdiv hr, fun hc => hc.2.2.2.2.2.2 hamp⟩

end
end MandelbrotArea.Periods.QuadTransferPairRamifiedOriginPerturbBridge
