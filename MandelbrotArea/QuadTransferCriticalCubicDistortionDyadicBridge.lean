module

public import MandelbrotArea.QuadTransferSurgeryTwelvefoldCompletionBridge
public import MandelbrotArea.CriticalCoverage
public import MandelbrotArea.CubicCoverage
public import MandelbrotArea.DeepCoverage
public import MandelbrotArea.DerivativeCoverage
public import MandelbrotArea.DistortionCoverage
public import MandelbrotArea.DistortionMeanCoverage
public import MandelbrotArea.DoubleCoverage
public import MandelbrotArea.DyadicCoverage

/-!
# Pass 111: Critical, Cubic, Deep, Derivative, Distortion, Double & Dyadic Coverage Bridge

Bridges eight prebuilt coverage modules (`CriticalCoverage`, `CubicCoverage`, `DeepCoverage`,
`DerivativeCoverage`, `DistortionCoverage`, `DistortionMeanCoverage`, `DoubleCoverage`,
`DyadicCoverage`) onto `Renorm.InfiniteReturns`, `frontier M`, `Landing.influence`, and
`coreExceptional`:

1. `critical_cubic_deep_derivative_null`: zero-area elimination of the union of
   `Visits.{fourth_coverage, core_coverage}`, `Visits.spaced_coverage`, `DeepReturn`, and
   `Sublevel.coverage`.
2. `distortion_mean_double_coverage_null`: zero-area elimination of the union of
   `Distortion.{uniform, adaptive, logarithmic}`, `Distortion.{mean_coverage, mean_sequence}`,
   and `Punctures.Double.{coverage, finite_sets}`.
3. `coreExceptional_critical_cubic_deep_derivative_obstructions`: simultaneous pointwise
   `Visits.obstruction`, `Visits.eventual_rivals`, eventual `¬ DeepReturn`, and eventual
   `¬ Sublevel.isolated` on `coreExceptional ∩ InfiniteReturns \ attracting`.
4. `coreExceptional_frequent_rivals_and_double_neighbors`: universal `K > 0` from
   `Visits.frequent_rivals` on `coreExceptional ∩ InfiniteReturns` paired with
   `Punctures.Double.neighbors` on `coreExceptional \ attracting`.
5. `coreExceptional_distortion_and_mean_obstructions`: `Distortion.forced_excess` paired
   with finiteness of bounded-cost chart families and frequent adaptive-cost failures on
   `coreExceptional`.
6. `dyadic_itinerary_frontier_divergence_and_coreExceptional_exclusion`: every
   `Doubling.Itinerary t` places `-(t : ℂ)` in `exceptional ∩ frontier M` with non-summable
   `Landing.influence`, cofinite accumulation of hyperbolic component centers, and hence
   `-(t : ℂ) ∉ coreExceptional`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferCriticalCubicDistortionDyadicBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Landing
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Distortion
open MandelbrotArea.Periods.Doubling

/-- **Zero-area elimination of `Critical`, `Cubic`, `Deep`, and `Derivative` (`Sublevel`) coverage loci:** -/
public theorem critical_cubic_deep_derivative_null :
    volume {c : ℂ |
      (Renorm.InfiniteReturns c ∧
        ((∃ C : ℝ, 0 < C ∧ ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ C ∧ ∃ B, Visits.FourthTest c n B) ∨
         (∃ᶠ n : ℕ in atTop, (∃ A K, Renorm.Clear.Core c n A K) ∧ ∃ B, Visits.FourthTest c n B))) ∨
      (c ∉ attracting ∧ ∃ C : ℝ, 0 < C ∧ ∃ᶠ n : ℕ in atTop, ‖dyn c n‖ ≤ C ∧
        ∃ H : ↑components, period H = n ∧ Visits.spaced c H) ∨
      (∃ᶠ n : ℕ in atTop, Renorm.DeepReturn c n) ∨
      (∃ A : ℝ, 0 < A ∧ ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ Sublevel.isolated c n (32 * A))} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c (⟨hinf, ⟨C, hC, hf⟩ | hcore⟩ | ⟨hna, C, hC, hsp⟩ | hdeep | ⟨A, hA, hiso⟩)
  · exact Visits.fourth_coverage hinf hC hf
  · exact Visits.core_coverage hinf hcore
  · exact Visits.spaced_coverage hna hC hsp
  · exact (Renorm.deep_coverage hdeep).2.2
  · exact Sublevel.coverage hA hiso

/-- **Zero-area elimination of `Distortion`, `DistortionMean`, and `Double` coverage loci:** -/
public theorem distortion_mean_double_coverage_null :
    volume {c : ℂ |
      (∃ r M : ℝ, 0 < r ∧ r ≤ 1 ∧ {V | Distortion.Chart c V r M}.Infinite) ∨
      (∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∃ s : Finset ↑components, s.card = n ∧
        ∀ V ∈ s, ∃ r M, 0 < r ∧ r ≤ 1 ∧ Distortion.Chart c V r M ∧ Distortion.rate r * M ≤ B + Real.log n) ∨
      (∃ (B : ℝ) (v : ℕ → ↑components), Injective v ∧
        ∀ j, ∃ r M, 0 < r ∧ r ≤ 1 ∧ Distortion.Chart c (v j) r M ∧
          Distortion.rate r * M ≤ B + Real.log ((j : ℝ) + 1)) ∨
      (∃ K B : ℝ, 0 < K ∧ 0 < B ∧ {H | Distortion.Balanced c H K B}.Infinite) ∨
      (∃ (K B : ℝ) (V : ℕ → ↑components), 0 < K ∧ 0 < B ∧ Injective V ∧
        ∀ j : ℕ, Distortion.Balanced c (V j) (K * Real.sqrt ((j : ℝ) + 1)) B) ∨
      (c ∉ attracting ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧
        Punctures.Double.Spaced H (δ * dist c (central H).val)) ∨
      (∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∃ I : Finset ↑components, I.card = n ∧
        ∀ H ∈ I, ∃ R, 0 < R ∧ dist c (central H).val ^ 2 ≤ L * n * R ^ 2 ∧
          Punctures.Double.Spaced H R)} = 0 := by
  refine measure_mono_null ?_ Renorm.Landing.all_ample_null
  rintro c (⟨r, M, hr0, hr1, hinf⟩ | ⟨B, hadapt⟩ | ⟨B, v, hinj, hlog⟩ | ⟨K, B, hK, hB, hmean⟩ | ⟨K, B, V, hK, hB, hinj, hseq⟩ | ⟨hna, δ, hδ, hdbl⟩ | ⟨L, hL, hfin⟩)
  · exact Distortion.uniform hr0 hr1 hinf
  · exact Distortion.adaptive hadapt
  · exact Distortion.logarithmic v hinj hlog
  · exact Distortion.mean_coverage hK hB hmean
  · exact Distortion.mean_sequence hK hB V hinj hseq
  · exact Punctures.Double.coverage hna hδ hdbl
  · exact Punctures.Double.finite_sets L hL hfin

/-- **Simultaneous `Critical`, `Cubic`, `DeepReturn`, and `Sublevel.isolated` obstructions on `coreExceptional ∩ InfiniteReturns \ attracting`:** -/
public theorem coreExceptional_critical_cubic_deep_derivative_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) (hinf : Renorm.InfiniteReturns c) (hna : c ∉ attracting) :
    (∀ {C : ℝ}, 0 < C → ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ C → ∀ B, 0 < B →
      clearance c n B → 2 * ‖critical n c‖ ≤ B →
      Visits.signedSum c n = 0 ∨ B ^ 2 ≤ 12800 * ‖critical n c‖ ^ 2 * Visits.logWidth B * Visits.fourth c n) ∧
    (∀ {C : ℝ}, 0 < C → ∀ᶠ n : ℕ in atTop, ‖dyn c n‖ ≤ C → ∀ H : ↑components, period H = n → Visits.rival c H) ∧
    (∀ᶠ n : ℕ in atTop, ¬ Renorm.DeepReturn c n) ∧
    (∀ {A : ℝ}, 0 < A → ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → ¬ Sublevel.isolated c n (32 * A)) := by
  refine ⟨fun hC => Visits.obstruction hinf hc.2.2.2.2.2.2 hC,
    fun hC => Visits.eventual_rivals hna hc.2.2.2.2.2.2 hC, ?_, fun {A} hA => ?_⟩
  · exact not_frequently.mp fun h => hc.2.2.2.2.2.2 (Renorm.deep_coverage h).2.2
  · have hnot : ¬ (∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ Sublevel.isolated c n (32 * A)) :=
      fun h => hc.2.2.2.2.2.2 (Sublevel.coverage hA h)
    filter_upwards [not_frequently.mp hnot] with n hn hdyn hiso
    exact hn ⟨hdyn, hiso⟩

/-- **Universal `frequent_rivals` on `coreExceptional ∩ InfiniteReturns` and `Double.neighbors` on `coreExceptional \ attracting`:** -/
public theorem coreExceptional_frequent_rivals_and_double_neighbors :
    (∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ}, c ∈ coreExceptional → Renorm.InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ ‖dyn c (i + 1)‖ < K ∧
        ∀ H : ↑components, period H = i + 1 → Visits.rival c H) ∧
    (∀ {c : ℂ}, c ∈ coreExceptional → c ∉ attracting → ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
        ∃ G : ↑components, (period G < period H ∨ period G = 2 * period H) ∧
          dist (central G).val (central H).val < δ * dist c (central H).val) := by
  constructor
  · obtain ⟨K, hK, hfr⟩ := Visits.frequent_rivals
    exact ⟨K, hK, fun hc hinf => hfr _ hinf hc.2.2.2.2.2.2⟩
  · exact fun {_} hc hna {_} hδ => Punctures.Double.neighbors hna hc.2.2.2.2.2.2 hδ

/-- **`Distortion` chart-finiteness, adaptive-cost failure, and `DistortionMean` `forced_excess` on `coreExceptional`:** -/
public theorem coreExceptional_distortion_and_mean_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) :
    (∀ {r M : ℝ}, 0 < r → r ≤ 1 → {V | Distortion.Chart c V r M}.Finite) ∧
    (∀ B : ℝ, ∃ᶠ n : ℕ in atTop, ∀ s : Finset ↑components, s.card = n →
      ∃ V ∈ s, ∀ r M, 0 < r → r ≤ 1 → Distortion.Chart c V r M → B + Real.log n < Distortion.rate r * M) ∧
    (∀ {K B : ℝ}, 0 < K → 0 < B → ∀ᶠ j : ℕ in atTop, ∀ H : ↑components, j ≤ period H →
      let a := (central H).val
      let p := period H
      ∀ R m, 0 < R → dist c a ≤ K * R → m < p → m * (2 ^ (m + 1) - 2) ≤ p →
        B * Distortion.spatial a m (Distortion.probe a (p - 1) B) < Distortion.capMean a R (p + m)) := by
  refine ⟨fun hr0 hr1 => Set.not_infinite.mp fun hinf => hc.2.2.2.2.2.2 (Distortion.uniform hr0 hr1 hinf),
    fun B => ?_, fun hK hB => Distortion.forced_excess hc.2.2.2.2.2.2 hK hB⟩
  have hnot : ¬ (∀ᶠ n : ℕ in atTop, ∃ s : Finset ↑components, s.card = n ∧
      ∀ V ∈ s, ∃ r M, 0 < r ∧ r ≤ 1 ∧ Distortion.Chart c V r M ∧ Distortion.rate r * M ≤ B + Real.log n) :=
    fun h => hc.2.2.2.2.2.2 (Distortion.adaptive h)
  refine (not_eventually.mp hnot).mono fun n hn s hcard => ?_
  by_contra hall
  push Not at hall
  exact hn ⟨s, hcard, hall⟩

/-- **`Doubling.Itinerary` frontier/kernel divergence and `coreExceptional` exclusion:** -/
public theorem dyadic_itinerary_frontier_divergence_and_coreExceptional_exclusion
    {t : ℝ} (ht : Doubling.Itinerary t) :
    (-(t : ℂ)) ∈ exceptional ∧ (-(t : ℂ)) ∈ frontier M ∧
    ¬ Summable (Renorm.Landing.influence (-(t : ℂ))) ∧
    (∀ r : ℝ, 0 < r → ∃ᶠ U : ↑components in cofinite, dist (-(t : ℂ)) (central U).val < r) ∧
    (-(t : ℂ)) ∉ coreExceptional := by
  obtain ⟨hexc, hamp⟩ := ht.coverage
  have hdiv : ¬ Summable (Renorm.Landing.influence (-(t : ℂ))) := Renorm.Landing.divergence hamp
  exact ⟨hexc, Renorm.Landing.ample_boundary hamp, hdiv,
    fun _ hr => Renorm.Landing.recurrent hdiv hr, fun hc => hc.2.2.2.2.2.2 hamp⟩

end
end MandelbrotArea.Periods.QuadTransferCriticalCubicDistortionDyadicBridge
