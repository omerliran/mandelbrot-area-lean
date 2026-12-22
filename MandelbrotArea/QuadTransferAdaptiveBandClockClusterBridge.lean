module

public import MandelbrotArea.QuadTransferContactFullPullGenericKneadingBridge
public import MandelbrotArea.AdaptiveCoverage
public import MandelbrotArea.ArcCoverage
public import MandelbrotArea.BackwardCoverage
public import MandelbrotArea.BandCoverage
public import MandelbrotArea.BranchCoverage
public import MandelbrotArea.ClearCoverage
public import MandelbrotArea.ClockCoverage
public import MandelbrotArea.ClusterCoverage

/-!
# Pass 113: Adaptive, Arc, Backward, Band, Branch, Clear, Clock & Cluster Coverage Bridge

Bridges eight prebuilt coverage modules (`AdaptiveCoverage`, `ArcCoverage`, `BackwardCoverage`,
`BandCoverage`, `BranchCoverage`, `ClearCoverage`, `ClockCoverage`, `ClusterCoverage`) onto
`Renorm.InfiniteReturns`, `frontier M`, `Landing.influence`, and `coreExceptional`:

1. `adaptive_band_arc_backward_branch_null`: zero-area elimination of `BlockData.Successive`,
   `Bands`, `Arc.coverage`, `Backward.{coverage, level_coverage}`, and `Rigidity.coverage` (`Anchored`).
2. `clock_cluster_coverage_null`: zero-area elimination inside `ℂ \ attracting` of
   `Contacts.Folds.clock_coverage` and `Cluster.{nearest_coverage, product_coverage, coverage}`.
3. `adaptive_and_band_frontier_divergence_and_coreExceptional_exclusion`: both
   `BlockData.Successive` and `Bands` place `c` in `exceptional ∩ frontier M` with
   `PrimitiveInfinite c`, non-summable `Landing.influence`, cofinite center accumulation, and
   `c ∉ coreExceptional`.
4. `coreExceptional_backward_and_branch_obstructions`: simultaneous `Backward.real_failure`,
   derived `Backward.{coverage, level_coverage}` obstructions, and derived `Rigidity.Anchored`
   obstruction on `coreExceptional`.
5. `coreExceptional_clock_and_cluster_universal_crowding`: `Contacts.Folds.clock_obstruction`
   and `Cluster.crowded` on `coreExceptional \ attracting`, paired with universal
   `Cluster.alternative` on `coreExceptional ∩ InfiniteReturns`.
6. `clear_family_uniform_score_and_arc_area_exclusion`: `Clear.family` uniform `4608^2`
   score bound for dominated `Clear.Core` levels on `coreExceptional`, paired with
   `Periods.ample_of_area` exclusion on `coreExceptional`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferAdaptiveBandClockClusterBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Landing
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Rigidity

/-- **Zero-area elimination of `Adaptive`, `Band`, `Arc`, `Backward`, and `Branch` (`Anchored`) coverage loci:** -/
public theorem adaptive_band_arc_backward_branch_null :
    volume {c : ℂ |
      (∃ q m, BlockData.Successive c q m) ∨
      (∃ q m, Bands c q m) ∨
      (∃ (U : ℕ → ↑components) (K : ℝ), Injective U ∧ 0 < K ∧
        ∀ j : ℕ, ∃ b d F w, Periods.Arc (U j) b d F ∧
          (period (U j) : ℝ) ≤ Real.exp (K * (j + 1)) ∧ Real.exp (-(K * (j + 1))) ≤ d ∧
          dist w b ≤ d / (40 * period (U j)) ∧ F w = c) ∨
      (∃ R K : ℝ, 0 < R ∧ ∃ᶠ n : ℕ in atTop, ∃ z, Backward.Fits c z n K ∧ Rigidity.phaseValue c n z ≤ R) ∨
      (∃ K δ : ℝ, 0 < δ ∧ ∃ᶠ n : ℕ in atTop, Backward.FitsLevel c n K δ) ∨
      (∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n : ℕ in atTop, Rigidity.Anchored c n δ)} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c (⟨q, m, hs⟩ | ⟨q, m, hb⟩ | ⟨U, K, hinj, hK, harc⟩ | ⟨R, K, hR, hbw⟩ | ⟨K, δ, hδ, hlev⟩ | ⟨δ, hδ, hanch⟩)
  · exact hs.coverage.2.2
  · exact hb.coverage.2.2
  · exact Periods.Arc.coverage U hinj hK harc
  · exact Backward.coverage hR hbw
  · exact (Backward.level_coverage hδ hlev).2
  · exact (Rigidity.coverage hδ hanch).2

/-- **Zero-area elimination inside `ℂ \ attracting` of `Clock` and `Cluster` coverage loci:** -/
public theorem clock_cluster_coverage_null :
    volume {c : ℂ | c ∉ attracting ∧
      ((∃ K A : ℝ, 0 < K ∧ 0 < A ∧ ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A ∧
          K * ((n : ℝ) + 1) ≤ Contacts.gain c n * Real.log ((n : ℝ) + 2)) ∨
       (∃ B : ℝ, 0 < B ∧ ∃ᶠ n in atTop, ∃ H : ↑components, Cluster.Nearest c n H ∧
          dist c (central H).val * jac H ≤ B) ∨
       (∃ C B : ℝ, 1 ≤ C ∧ 0 < B ∧ ∃ᶠ n in atTop, Low c C n ∧
          ∃ (H : ↑components) (I : Finset ↑components) (L : ℝ),
            Cluster.Fit c C n H I L (n / period H) ∧
            Cluster.influence c n H (I.erase H) ≤ B ^ (n / period H)) ∨
       (∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components,
          Cluster.Nearest c n H ∧ Cluster.count c C n H ≤ m * (n / period H)))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c ⟨hna, hdisj⟩
  rcases hdisj with ⟨K, A, hK, hA, hclk⟩ | ⟨B, hB, hnr⟩ | ⟨C, B, hC, hB, hpr⟩ | ⟨C, m, hC, hcl⟩
  · exact Contacts.Folds.clock_coverage hna hK hA hclk
  · exact Cluster.nearest_coverage hna hB hnr
  · exact Cluster.product_coverage hC hna hB hpr
  · exact Cluster.coverage hC hna m hcl

/-- **`BlockData.Successive` and `Bands` frontier/kernel divergence and `coreExceptional` exclusion:** -/
public theorem adaptive_and_band_frontier_divergence_and_coreExceptional_exclusion
    {c : ℂ} (h : (∃ q m, BlockData.Successive c q m) ∨ (∃ q m, Bands c q m)) :
    c ∈ exceptional ∧ Renorm.PrimitiveInfinite c ∧ c ∈ frontier M ∧
    ¬ Summable (Renorm.Landing.influence c) ∧
    (∀ r : ℝ, 0 < r → ∃ᶠ U : ↑components in cofinite, dist c (central U).val < r) ∧
    c ∉ coreExceptional := by
  have hcov : c ∈ exceptional ∧ Renorm.PrimitiveInfinite c ∧ Ample c := by
    rcases h with ⟨q, m, hs⟩ | ⟨q, m, hb⟩
    · exact hs.coverage
    · exact hb.coverage
  obtain ⟨hexc, hprim, hamp⟩ := hcov
  have hdiv : ¬ Summable (Renorm.Landing.influence c) := Renorm.Landing.divergence hamp
  exact ⟨hexc, hprim, Renorm.Landing.ample_boundary hamp, hdiv,
    fun _ hr => Renorm.Landing.recurrent hdiv hr, fun hc => hc.2.2.2.2.2.2 hamp⟩

/-- **Pointwise `Backward` and `Branch` (`Anchored`) obstructions on `coreExceptional`:** -/
public theorem coreExceptional_backward_and_branch_obstructions :
    (∀ {t : ℝ}, (t : ℂ) ∈ coreExceptional → ∀ K : ℝ, ∀ᶠ q in atTop,
      Row t q → ∃! z, Shadow t q z ∧ ¬ Backward.Fits (t : ℂ) z (q - 1) K) ∧
    (∀ {c : ℂ}, c ∈ coreExceptional →
      (∀ {R : ℝ}, 0 < R → ∀ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z, Backward.Fits c z n K → R < Rigidity.phaseValue c n z) ∧
      (∀ {δ : ℝ}, 0 < δ → ∀ K : ℝ, ∀ᶠ n : ℕ in atTop, ¬ Backward.FitsLevel c n K δ) ∧
      (∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop, ¬ Rigidity.Anchored c n δ)) := by
  refine ⟨fun {_} ht K => Backward.real_failure ht.2.2.2.2.2.2 K, fun {c} hc => ⟨?_, ?_, ?_⟩⟩
  · intro R hR K
    have hnot : ¬ (∃ᶠ n : ℕ in atTop, ∃ z, Backward.Fits c z n K ∧ Rigidity.phaseValue c n z ≤ R) :=
      fun h => hc.2.2.2.2.2.2 (Backward.coverage hR h)
    filter_upwards [not_frequently.mp hnot] with n hn z hfit
    exact lt_of_not_ge fun hle => hn ⟨z, hfit, hle⟩
  · intro δ hδ K
    exact not_frequently.mp fun h => hc.2.2.2.2.2.2 (Backward.level_coverage hδ h).2
  · intro δ hδ
    exact not_frequently.mp fun h => hc.2.2.2.2.2.2 (Rigidity.coverage hδ h).2

/-- **Pointwise `Clock` and `Cluster` crowding on `coreExceptional \ attracting` plus universal `Cluster.alternative` on `coreExceptional ∩ InfiniteReturns`:** -/
public theorem coreExceptional_clock_and_cluster_universal_crowding :
    (∀ {c : ℂ}, c ∈ coreExceptional → c ∉ attracting →
      (∀ {K A : ℝ}, 0 < K → 0 < A → ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A →
        Contacts.gain c n * Real.log ((n : ℝ) + 2) < K * ((n : ℝ) + 1)) ∧
      (∀ {C : ℝ}, 1 ≤ C → ∀ m : ℕ, ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components,
        Cluster.Nearest c n H → m * (n / period H) < Cluster.count c C n H)) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c →
      (∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Cluster.Nearest c n H) ∧
      ∀ m : ℕ, ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
        m * (n / period H) < Cluster.count c C n H) := by
  constructor
  · intro c hc hna
    exact ⟨fun hK hA => Contacts.Folds.clock_obstruction hna hc.2.2.2.2.2.2 hK hA,
           fun hC m => Cluster.crowded hC hna hc.2.2.2.2.2.2 m⟩
  · obtain ⟨C, hC, halt⟩ := Cluster.alternative
    refine ⟨C, hC, fun hc hinf => ?_⟩
    obtain ⟨hfreq, hdisj⟩ := halt _ hinf
    exact ⟨hfreq, hdisj.resolve_left hc.2.2.2.2.2.2⟩

/-- **Uniform `Clear.family` score ceiling for dominated `Clear.Core` levels and `Periods.ample_of_area` exclusion on `coreExceptional`:** -/
public theorem clear_family_uniform_score_and_arc_area_exclusion :
    (∀ {A : ℕ → ℝ} {R : ℝ}, Summable A → (∀ i, 0 ≤ A i) → 0 < R →
      ∃ N, ∀ {c : ℂ}, c ∈ coreExceptional → ∀ n ≥ N, SummableOrbit.Dominated A c (n + 1) →
        ∀ K, Renorm.Clear.Core c n R K →
          ∃ C : ↑components, period C = n + 1 ∧ score c C ≤ 4608 ^ 2) ∧
    (∀ {c : ℂ}, c ∈ coreExceptional → ∀ (U : ℕ → ↑components), Injective U → ∀ {K : ℝ}, 0 < K →
      ∃ j : ℕ, K * ((j : ℝ) + 1) * volume.real (U j).val < dist c (central (U j)).val ^ 2 * π) := by
  constructor
  · intro A R hs hp hR
    obtain ⟨N, hN⟩ := Renorm.Clear.family hs hp hR
    exact ⟨N, fun hc n hn hdom K hcore => hN _ hc.1 n hn hdom K hcore⟩
  · intro c hc U hinj K hK
    by_contra hall
    push Not at hall
    exact hc.2.2.2.2.2.2 (Periods.ample_of_area U hinj hK hall)

end
end MandelbrotArea.Periods.QuadTransferAdaptiveBandClockClusterBridge
