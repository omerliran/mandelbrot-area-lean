module

public import MandelbrotArea.QuadTransferRamifiedSuffixTravelViewBridge
public import MandelbrotArea.TwinCoverage
public import MandelbrotArea.GuardedReturns
public import MandelbrotArea.GuardedGap

/-!
# Pass 92: Stable Paired-Coverage Nullity, Guarded Paired-Return Dichotomy, and `GuardedGap` Bounds

Bridges prebuilt `TwinCoverage`, `TwinReturns`, `GuardedReturns`, and `GuardedGap` directly onto
`Renorm.InfiniteReturns` and `coreExceptional`:

1. `infiniteReturns_stable_paired_coverage_null`: zero-area elimination inside `InfiniteReturns`
   of parameters admitting infinitely many `Paired c i ε L φ` returns with `η ≤ ‖dyn c (i + 1)‖`
   and `stable c i (φ 0) (cap ε L η)`.
2. `coreExceptional_paired_no_pass_and_unstable_or_small_dyn`: on `InfiniteReturns ∩ coreExceptional`,
   eventually every `Paired c i ε L φ` obeys `¬ Return.Pass c i`, `stable → ‖dyn c (i + 1)‖ < η`,
   `‖dyn c (i + 1)‖ ≤ L`, and `‖critical i c‖ ≤ 64 * ‖φ 0‖ * ‖mulAt c (φ 0) (i + 1)‖`.
3. `coreExceptional_guarded_paired_returns_dichotomy`: universal `κ, β, ε, K > 0` forcing
   infinitely many arbitrarily small `Guarded` paired returns on every `InfiniteReturns ∩ coreExceptional`
   parameter where `¬ Return.Pass c i`, `stable → ‖dyn c (i + 1)‖ < η`, and
   `η ≤ ‖dyn c (i + 1)‖ → Compete c (i + 1) (66 * reach c (φ 0) (i + 1)) ∧ ¬ Contact c (φ 0) (i + 1)`.
4. `infiniteReturns_twin_returns_and_guarded_earlier`: packages universal `twin_returns`
   (with `(quad c)^[i + 1] (φ 0) = 0`) and `Guarded.earlier` orbit bounds.
5. `paired_stable_qualifies_and_center`: packages `Paired.qualifies` and `Paired.center`
   (`∃ U, period U = i + 1 ∧ score c U ≤ (3 * B) ^ 2`).
6. `infiniteReturns_guarded_sample_gap_bound`: packages `GuardedGap.sample_gap` Jacobian
   ceilings and `GuardedGap.depth_of_gap` on `InfiniteReturns`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferTwinCoverageGuardedReturnsBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open Rigidity.Backward Rigidity.Moving
open MandelbrotArea.Rigidity
open MandelbrotArea.Schottky

/-- **Zero-area elimination of infinitely many stable paired returns with `η ≤ ‖dyn c (i + 1)‖`:** -/
public theorem infiniteReturns_stable_paired_coverage_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧
      ∃ (ε L η : ℝ), 0 < ε ∧ 0 < L ∧ 0 < η ∧
        ∃ᶠ i : ℕ in atTop, η ≤ ‖dyn c (i + 1)‖ ∧
          ∃ φ, Paired c i ε L φ ∧ stable c i (φ 0) (cap ε L η)} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, ε, L, η, hε, hL, hη, hfreq⟩
  exact ⟨hinf, stable_coverage hε hL hη hfreq⟩

/-- **Eventual `¬ Return.Pass`, instability/small-`dyn`, forward bound, and lower bound for `Paired` on `coreExceptional`:** -/
public theorem coreExceptional_paired_no_pass_and_unstable_or_small_dyn {c : ℂ}
    (hc : c ∈ coreExceptional) {ε L η : ℝ} (hε : 0 < ε) (hL : 0 < L) (hη : 0 < η) :
    ∀ᶠ i : ℕ in atTop, ∀ φ, Paired c i ε L φ →
      ¬ Return.Pass c i ∧
      (stable c i (φ 0) (cap ε L η) → ‖dyn c (i + 1)‖ < η) ∧
      ‖dyn c (i + 1)‖ ≤ L ∧
      ‖critical i c‖ ≤ 64 * ‖φ 0‖ * ‖mulAt c (φ 0) (i + 1)‖ := by
  filter_upwards [no_coverage hc.2.2.2.2.2.2 hε hL hη] with i hi φ hpair
  obtain ⟨hnp, hst⟩ := hi φ hpair
  exact ⟨hnp, hst, hpair.forward hε, hpair.lower⟩

/-- **Synthesis on `InfiniteReturns ∩ coreExceptional`: universal `κ, β, ε, K > 0` forcing infinitely
many arbitrarily small `Guarded` paired returns with `¬ Pass`, `stable → ‖dyn‖ < η`, and
`η ≤ ‖dyn‖ → Compete (66 * reach) ∧ ¬ Contact`:** -/
public theorem coreExceptional_guarded_paired_returns_dichotomy :
    ∃ κ β ε K : ℝ, 0 < κ ∧ 0 < β ∧ 0 < ε ∧ 0 < K ∧
      ∀ {c : ℂ}, Renorm.InfiniteReturns c → c ∈ coreExceptional →
        ∀ {δ η : ℝ}, 0 < δ → 0 < η →
          ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ Guarded c i κ β ∧
            ∃ φ, Paired c i ε K φ ∧
              ¬ Return.Pass c i ∧
              (stable c i (φ 0) (cap ε K η) → ‖dyn c (i + 1)‖ < η) ∧
              (η ≤ ‖dyn c (i + 1)‖ →
                Compete c (i + 1) (66 * reach c (φ 0) (i + 1)) ∧ ¬ Contact c (φ 0) (i + 1)) := by
  obtain ⟨κ, β, ε, K, hκ, hβ, hε, hK, hgr⟩ := guarded_returns
  refine ⟨κ, β, ε, K, hκ, hβ, hε, hK, fun {c} hinf hc {δ η} hδ hη ↦ ?_⟩
  have hfreq := hgr c hinf δ hδ
  have hnc := no_coverage hc.2.2.2.2.2.2 hε hK hη
  have hcrowd :=
    QuadTransferRamifiedSamplesIsolatedDelayBridge.coreExceptional_guarded_paired_crowding_and_no_contact
      hinf hc hκ hβ hε hη K
  refine (hfreq.and_eventually (hnc.and hcrowd)).mono ?_
  rintro i ⟨⟨hcrit, hguard, φ, hpair⟩, hno, hcr⟩
  obtain ⟨hnp, hst⟩ := hno φ hpair
  exact ⟨hcrit, hguard, φ, hpair, hnp, hst, fun hdyn ↦ hcr hguard hdyn φ hpair⟩

/-- **Universal `twin_returns` (with exact return `(quad c)^[i + 1] (φ 0) = 0`) and `Guarded.earlier` bounds:** -/
public theorem infiniteReturns_twin_returns_and_guarded_earlier :
    (∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ c, Renorm.InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧
        ∃ φ, Paired c i ε K φ ∧ (quad c)^[i + 1] (φ 0) = 0) ∧
    (∀ {c : ℂ} {i j : ℕ} {κ β : ℝ}, Guarded c i κ β → Renorm.InfiniteReturns c → j ≤ i →
      mass c i κ β * ‖critical i c‖ ^ 2 < 36 * ‖critical j c‖ ^ 2 ∧
      mass c i κ β * ‖critical i c‖ ^ 2 * ‖dyn c j‖ ≤ 4 * ‖critical j c‖) := by
  refine ⟨?_, fun hg hinf hj ↦ hg.earlier hinf hj⟩
  obtain ⟨ε, K, hε, hK, htr⟩ := twin_returns
  refine ⟨ε, K, hε, hK, fun c hinf δ hδ ↦ (htr c hinf δ hδ).mono ?_⟩
  rintro i ⟨hcrit, φ, hpair⟩
  exact ⟨hcrit, φ, hpair, hpair.returns⟩

/-- **Stable `Paired` return qualification (`CentralInverse`) and component creation (`score ≤ (3 * B) ^ 2`):** -/
public theorem paired_stable_qualifies_and_center {c : ℂ} {i : ℕ} {ε L B : ℝ} {φ : ℂ → ℂ}
    (hpair : Paired c i ε L φ) (hsize : twinSize c i (φ 0) ≤ B) (hstab : stable c i (φ 0) B) :
    (∃ r ψ, CentralInverse c i r ψ ∧ c ≠ ψ 0 ∧ Qualified c (ψ 0) i r ∧
      4 * phaseValue c i (ψ 0) ≤ B) ∧
    (∃ U : ↑components, period U = i + 1 ∧ score c U ≤ (3 * B) ^ 2) :=
  ⟨hpair.qualifies hsize hstab, hpair.center hsize hstab⟩

/-- **`GuardedGap` Jacobian ceiling (`sample_gap`) and `depth_of_gap` on `Renorm.InfiniteReturns`:** -/
public theorem infiniteReturns_guarded_sample_gap_bound :
    (∀ {L A : ℝ}, 0 < L → 0 < A →
      ∃ D T : ℝ, 1 ≤ D ∧ 0 < T ∧ ∀ {c : ℂ} {n : ℕ} {κ β δ : ℝ} {H : ↑components},
        Renorm.InfiniteReturns c → Sample c n κ β L → ‖dyn c (n + 1)‖ ≤ A →
        period H = n + 1 → Gap c H δ → D ≤ δ * mass c n κ β ^ 5 →
        dist c (central H).val * jac H ≤ T) ∧
    (∀ {c : ℂ} {n : ℕ} {κ β δ L K : ℝ} {H : ↑components},
      Renorm.InfiniteReturns c → 0 < L → Sample c n κ β L → period H = n + 1 →
      Gap c H δ → demand L K ≤ δ * mass c n κ β ^ 5 →
      Gap c H 1 ∧ Contacts.Deep c (period H - 1) K) :=
  ⟨fun hL hA ↦ let ⟨D, T, hD, hT, hsg⟩ := sample_gap hL hA
     ⟨D, T, hD, hT, fun hinf hs hdyn hper hgap hmass ↦
       hsg hinf.exceptional_mem.2 hs hdyn hper hgap hmass⟩,
   fun hinf hL hs hper hgap hdem ↦ depth_of_gap hinf.exceptional_mem.2 hL hs hper hgap hdem⟩

end
end MandelbrotArea.Periods.QuadTransferTwinCoverageGuardedReturnsBridge
