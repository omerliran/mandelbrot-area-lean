module

public import MandelbrotArea.QuadTransferSurgeryCoverageSixfoldBridge
public import MandelbrotArea.PushExitCoverage
public import MandelbrotArea.PushPeakCoverage
public import MandelbrotArea.PushRealCoverage
public import MandelbrotArea.PushRingCoverage
public import MandelbrotArea.CoverageFrontier
public import MandelbrotArea.CoverageKernel
public import MandelbrotArea.LocalCubicRateCoverage
public import MandelbrotArea.LocalCubicTargetCoverage

/-!
# Pass 107: Pushforward Coverage, Frontier/Kernel Divergence & LocalCubic Obstructions

Bridges all eight prebuilt coverage/frontier/kernel modules (`PushExitCoverage`,
`PushPeakCoverage`, `PushRealCoverage`, `PushRingCoverage`, `CoverageFrontier`,
`CoverageKernel`, `LocalCubicRateCoverage`, `LocalCubicTargetCoverage`) onto
`Renorm.InfiniteReturns`, `frontier M`, `Landing.influence`, and `coreExceptional`:

1. `infiniteReturns_push_exit_peak_ring_null`: zero-area elimination inside
   `Renorm.InfiniteReturns` of the union of `Pushforward.exit_coverage`,
   `Pushforward.coverage` (`separatedReturn`), and `Pushforward.Rings.coverage` (`Leap`).
2. `push_real_rapid_frontier_divergence_and_coreExceptional_obstruction`: real-slice
   `Pushforward.Interval.Rapid` implies `InfiniteReturns`, `frontier M`, non-summable
   `Landing.influence`, and cofinite accumulation of hyperbolic component centers — and is
   therefore eventually excluded along `HasLevel` on `coreExceptional`.
3. `exceptional_localCubic_rate_and_target_null`: zero-area elimination inside
   `exceptional \ attracting` of `LocalCubic.Rate.coverage`, `LocalCubic.Target.coverage`,
   and `LocalCubic.Target.one_step`.
4. `coreExceptional_push_exit_peak_ring_obstructions`: simultaneous pointwise
   `Pushforward.exit_obstruction`, `Pushforward.obstruction` (Peak), and
   `Pushforward.Rings.obstruction` (Ring) on `coreExceptional ∩ InfiniteReturns`.
5. `coreExceptional_localCubic_rate_exclusion`: pointwise `LocalCubic.Rate.excluded`
   zero-free `solid S` theorem on `coreExceptional \ attracting`.
6. `coreExceptional_localCubic_target_run_and_repeat_forcing`: pointwise `Run` and
   `Repeat` forcing on `coreExceptional` derived from `LocalCubic.Target.coverage` and
   `LocalCubic.Target.one_step`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferPushFrontierLocalCubicBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Landing
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Pushforward
open MandelbrotArea.Periods.Renorm.Visits.LocalCubic
open MandelbrotArea.Periods.Renorm.Visits.LocalCubic.Rate
open MandelbrotArea.Periods.Renorm.Visits.LocalCubic.Target
open MandelbrotArea.Periods.Susceptibility
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Schottky

/-- **Zero-area elimination of `PushExit`, `PushPeak`, and `PushRing` coverage loci inside `InfiniteReturns`:** -/
public theorem infiniteReturns_push_exit_peak_ring_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ((∃ L : ℝ, 0 < L ∧ ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧ ∃ B, 0 < B ∧
          clearance c n B ∧ 2 * ‖critical n c‖ ≤ B ∧
          ∃ m : ℕ, 0 < m ∧ Pushforward.signal B c n m ≤ exitArea c m (Pushforward.exitRadius B n)) ∨
       (∃ L : ℝ, 0 < L ∧ ∃ᶠ n in atTop, Pushforward.separatedReturn c n ∧ ‖dyn c (n + 1)‖ ≤ L) ∨
       (∃ L : ℝ, 0 < L ∧ ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L ∧ Pushforward.Rings.Leap c n))} = 0 := by
  refine measure_mono_null ?_ Landing.all_ample_null
  rintro c ⟨hinf, hdisj⟩
  rcases hdisj with ⟨L, hL, hexit⟩ | ⟨L, hL, hpeak⟩ | ⟨L, hL, hring⟩
  · exact Pushforward.exit_coverage hinf hL hexit
  · exact Pushforward.coverage hinf hL hpeak
  · exact Pushforward.Rings.coverage hinf hL hring

/-- **Real-slice `Pushforward.Interval.Rapid` frontier/kernel divergence and `coreExceptional` obstruction:** -/
public theorem push_real_rapid_frontier_divergence_and_coreExceptional_obstruction (d : ℝ) :
    ((∃ᶠ q in atTop, HasLevel d q ∧ Pushforward.Interval.Rapid d q) →
      Renorm.InfiniteReturns (d : ℂ) ∧ (d : ℂ) ∈ exceptional ∧ (d : ℂ) ∈ frontier M ∧
      ¬ Summable (Landing.influence (d : ℂ)) ∧
      ∀ r : ℝ, 0 < r → ∃ᶠ U : ↑components in cofinite, dist (d : ℂ) (central U).val < r) ∧
    ((d : ℂ) ∈ coreExceptional → ∀ᶠ q in atTop, HasLevel d q → ¬ Pushforward.Interval.Rapid d q) := by
  constructor
  · intro h
    obtain ⟨hinf, hexc, hamp⟩ := Pushforward.Interval.ample h
    have hdiv : ¬ Summable (Landing.influence (d : ℂ)) := Landing.divergence hamp
    exact ⟨hinf, hexc, Landing.ample_boundary hamp, hdiv, fun _ hr => Landing.recurrent hdiv hr⟩
  · intro hc
    have hnot : ¬ (∃ᶠ q in atTop, HasLevel d q ∧ Pushforward.Interval.Rapid d q) :=
      fun h => hc.2.2.2.2.2.2 (Pushforward.Interval.ample h).2.2
    filter_upwards [not_frequently.mp hnot] with q hq hlev hrap
    exact hq ⟨hlev, hrap⟩

/-- **Zero-area elimination of `LocalCubic.Rate` and `LocalCubic.Target` coverage loci inside `exceptional \ attracting`:** -/
public theorem exceptional_localCubic_rate_and_target_null :
    volume {c : ℂ | c ∈ exceptional ∧ c ∉ attracting ∧
      ((∃ (L A : ℝ) (q : ℕ), 1 ≤ L ∧ 0 < q ∧ 1 ≤ A ∧
          ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (D : ℝ) (S : Set ℂ),
            0 < D ∧ D < δ ∧ S ⊆ closedBall c (L * D) ∧ IsPreconnected S ∧
            IsCompact S ∧ c ∈ S ∧ (∀ y ∈ S, clear y (3 * D) (n + 1)) ∧
            (∀ y ∈ S, ∀ z ∈ ball y (2 * D), Delayed z n q) ∧ ‖dyn c (n + 1)‖ ≤ A ∧
            ∃ x ∈ solid S, ∃ i ≤ n, critical i x = 0) ∨
       (∃ (δ A ε : ℝ) (q N : ℕ), 0 < δ ∧ 0 < A ∧ 0 < ε ∧ 0 < q ∧ 0 < N ∧
          ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧
            ¬ Target.Initial c n q ε ∧ ¬ Target.Run c n q N ε) ∨
       (∃ (δ A ε : ℝ) (q : ℕ), 0 < δ ∧ 0 < A ∧ 0 < ε ∧ 0 < q ∧
          ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧
            ¬ Target.Initial c n q ε ∧ ¬ Target.Repeat c n q ε))} = 0 := by
  refine measure_mono_null ?_ Landing.all_ample_null
  rintro c ⟨hexc, hna, hdisj⟩
  rcases hdisj with ⟨L, A, q, hL, hq, hA, hrate⟩ | ⟨δ, A, ε, q, N, hδ, hA, hε, hq, hN, htarg⟩ | ⟨δ, A, ε, q, hδ, hA, hε, hq, hone⟩
  · exact Rate.coverage hna hL hq hA hrate
  · exact Target.coverage hexc hδ hA hε hq hN htarg
  · exact Target.one_step hexc hδ hA hε hq hone

/-- **Simultaneous pointwise `PushExit`, `PushPeak`, and `PushRing` obstructions on `coreExceptional ∩ InfiniteReturns`:** -/
public theorem coreExceptional_push_exit_peak_ring_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) (hinf : Renorm.InfiniteReturns c) {L : ℝ} (hL : 0 < L) :
    (∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L → ∀ B, 0 < B →
      clearance c n B → 2 * ‖critical n c‖ ≤ B → ∀ m : ℕ, 0 < m →
        exitArea c m (Pushforward.exitRadius B n) < Pushforward.signal B c n m) ∧
    (∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L → ∀ P A ε B, Peak c n P A ε →
      ε * ((n : ℝ) + 1) ^ 4 ≤ 1 / 2 → clearance c n B → B ≤ 2 * expense A n * ‖critical n c‖) ∧
    (∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ L → ∀ B, 0 < B →
      clearance c n B →
        B ^ 5 < 2 ^ 74 * (Pushforward.Rings.depth (n + 1) : ℝ) ^ 8 * ((n : ℝ) + 1) ^ 12 * ‖critical n c‖) :=
  ⟨Pushforward.exit_obstruction hinf hL hc.2.2.2.2.2.2,
   Pushforward.obstruction hinf hL hc.2.2.2.2.2.2,
   Pushforward.Rings.obstruction hinf hL hc.2.2.2.2.2.2⟩

/-- **Pointwise `LocalCubic.Rate.excluded` zero-free `solid S` theorem on `coreExceptional \ attracting`:** -/
public theorem coreExceptional_localCubic_rate_exclusion
    {c : ℂ} (hc : c ∈ coreExceptional) (hna : c ∉ attracting)
    {L A : ℝ} {q : ℕ} (hL : 1 ≤ L) (hq : 0 < q) (hA : 1 ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {D : ℝ} {S : Set ℂ},
      0 < D → D < δ → S ⊆ closedBall c (L * D) → IsPreconnected S →
      IsCompact S → c ∈ S → (∀ y ∈ S, clear y (3 * D) (n + 1)) →
      (∀ y ∈ S, ∀ z ∈ ball y (2 * D), Delayed z n q) → ‖dyn c (n + 1)‖ ≤ A →
      ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0 :=
  Rate.excluded hna hc.2.2.2.2.2.2 hL hq hA

/-- **Pointwise `LocalCubic.Target` `Run` and `Repeat` forcing on `coreExceptional`:** -/
public theorem coreExceptional_localCubic_target_run_and_repeat_forcing
    {c : ℂ} (hc : c ∈ coreExceptional) {δ A ε : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : 0 < A) (hε : 0 < ε) (hq : 0 < q) :
    (∀ {N : ℕ}, 0 < N → ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
      ¬ Target.Initial c n q ε → Target.Run c n q N ε) ∧
    (∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A → δ ≤ Contacts.gain c n →
      ¬ Target.Initial c n q ε → Target.Repeat c n q ε) := by
  constructor
  · intro N hN
    have hnot : ¬ (∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧
        ¬ Target.Initial c n q ε ∧ ¬ Target.Run c n q N ε) :=
      fun h => hc.2.2.2.2.2.2 (Target.coverage hc.1 hδ hA hε hq hN h)
    filter_upwards [not_frequently.mp hnot] with n hn hdyn hgain hinit
    exact not_not.mp fun hrun => hn ⟨hdyn, hgain, hinit, hrun⟩
  · have hnot : ¬ (∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ A ∧ δ ≤ Contacts.gain c n ∧
        ¬ Target.Initial c n q ε ∧ ¬ Target.Repeat c n q ε) :=
      fun h => hc.2.2.2.2.2.2 (Target.one_step hc.1 hδ hA hε hq h)
    filter_upwards [not_frequently.mp hnot] with n hn hdyn hgain hinit
    exact not_not.mp fun hrep => hn ⟨hdyn, hgain, hinit, hrep⟩

end
end MandelbrotArea.Periods.QuadTransferPushFrontierLocalCubicBridge
