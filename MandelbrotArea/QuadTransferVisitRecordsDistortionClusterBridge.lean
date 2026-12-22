module

public import MandelbrotArea.QuadTransferUniformReturnRateOmissionsBridge
public import MandelbrotArea.VisitBlocks
public import MandelbrotArea.VisitCluster
public import MandelbrotArea.VisitDistortion
public import MandelbrotArea.VisitGrowth
public import MandelbrotArea.VisitLog

/-!
# Pass 101: Universal Visit-Log Record Obstructions, Visit-Block Mass & Doubling, Cluster Slowdown, Compression/Distortion, and Exponential Spine Separation

Bridges the prebuilt `Visit*` family (`VisitBlocks`, `VisitCluster`, `VisitCompression`,
`VisitDistortion`, `VisitGrowth`, `VisitLog`, `VisitMass`, `VisitScale`, `VisitSpacing`)
with Pass 100's universal deep-return `PrefixTest` obstructions onto `Renorm.InfiniteReturns`
and `coreExceptional`:

1. `coreExceptional_universal_return_visitLog_record_obstruction`: combines Pass 100's
   `coreExceptional_universal_return_prefixTest_obstruction` with `VisitLog.common`:
   there is a **single universal constant `K > 0`** such that every `c ∈ coreExceptional`
   with `InfiniteReturns c` and every `δ > 0` has infinitely many returns `n` simultaneously
   satisfying `‖critical n c‖ < δ`, `‖dyn c (n + 1)‖ < K`, every `Chain` and `Isolated`
   chart at `n` failing `PrefixTest`, AND a strict record visit `j ≤ n` with
   `‖critical j c‖ < 20 * penalty n * ‖critical n c‖`,
   `1 ≤ 320 * penalty n * ‖critical n c‖ * ‖dyn c j‖`, and
   `1 ≤ 160 * penalty n * ‖dyn c (j + 1)‖`.
2. `infiniteReturns_visit_blocks_mass_and_doubling`: packages `VisitBlocks.big_record`,
   `VisitMass.mass`, `VisitMass.ordered`, `VisitSpacing.doubling`, and
   `VisitSpacing.omitted_center` on `InfiniteReturns`.
3. `infiniteReturns_visit_scale_and_log_penalty_package`: packages `VisitScale.previous`,
   `VisitScale.span_sq`, `VisitLog.optimize`, and `VisitLog.common`.
4. `visit_cluster_grouped_slow_and_prefix_package`: packages `Marked.Grouped.{initial,
   close, length, next, slow}` (`r * ‖mulAt c x j‖ ≤ 16`) and `Marked.offset`.
5. `visit_compression_distortion_and_next_mark_package`: packages `Visits.{quarter,
   compressed, small, distortion, scale, next_mark}` (`((m : ℝ) + 1) * W.reach s m ≤ 1 / 400`,
   `‖W.V s m‖ * W.reach s m ≤ 21 / 10`, `‖mark (W.param s) (W.q * (m + 1)) 1‖ ≤ 21 / 10`).
6. `visit_growth_exponential_spine_separation`: packages `Window.Visit.separation`
   (`(10 / 3 : ℝ) ^ m * ‖s - w‖ ≤ 2 * ‖W.spine s 0 (m + 1) - W.spine w 0 (m + 1)‖`) and
   `Window.Good.reverse`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferVisitRecordsDistortionClusterBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Renorm.RealBounds
open MandelbrotArea.Periods.Renorm.Contraction
open MandelbrotArea.Periods.Renorm.Contraction.Carve
open MandelbrotArea.Periods.Renorm.Contraction.Carve.Clearance
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.ReturnJet.Reciprocal
open MandelbrotArea.Periods.ReturnJet.Reciprocal.Translation
open MandelbrotArea.Schottky
open MandelbrotArea.Rigidity

/-- **Universal-constant deep-return `PrefixTest` + `VisitLog.common` record obstruction on `coreExceptional`:** -/
public theorem coreExceptional_universal_return_visitLog_record_obstruction :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ}, Renorm.InfiniteReturns c → c ∈ coreExceptional →
      ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
        ‖critical n c‖ < δ ∧ ‖dyn c (n + 1)‖ < K ∧
        (∀ f R, Chain c n f → ‖dyn c n‖ * ‖deriv f 0‖ = R → ¬ PrefixTest c n R) ∧
        (∀ R, Isolated c n R → ¬ PrefixTest c n R) ∧
        (∃ j ≤ n, (∀ i < j, ‖critical j c‖ < ‖critical i c‖) ∧
          ‖critical j c‖ < 20 * Visits.penalty n * ‖critical n c‖ ∧
          1 ≤ 320 * Visits.penalty n * ‖critical n c‖ * ‖dyn c j‖ ∧
          1 ≤ 160 * Visits.penalty n * ‖dyn c (j + 1)‖) := by
  obtain ⟨K, hK, hret⟩ :=
    QuadTransferUniformReturnRateOmissionsBridge.coreExceptional_universal_return_prefixTest_obstruction
  refine ⟨K, hK, fun {c} hinf hc δ hδ => ?_⟩
  exact (hret hinf hc δ hδ).mono fun n ⟨hcrit, hdyn, hnc, hni⟩ =>
    ⟨hcrit, hdyn, hnc, hni, Visits.common hinf n⟩

/-- **Visit-block mass, selected big record, and return-derivative doubling on `InfiniteReturns`:** -/
public theorem infiniteReturns_visit_blocks_mass_and_doubling
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) :
    (∀ {R : ℝ} {s k n i : ℕ}, 0 < R → Recurrence.clearance c (s - 1) (5 * R) →
      n ≤ s * k → i < n → ‖critical i c‖ ≤ R / 2 →
      1 ≤ 8 * R * ∑ j ∈ Finset.range n, Visits.amount c R j ∧
      ∃ j < n, Visits.selected c R j ∧ 1 ≤ 16 * R * k * ‖dyn c j‖) ∧
    (∀ {R : ℝ} {i j : ℕ}, 0 < R → i < j → Recurrence.clearance c (j - i) (5 * R) →
      ‖critical i c‖ ≤ R → ‖critical j c‖ ≤ R → 2 * ‖dyn c i‖ ≤ ‖dyn c j‖) ∧
    (∀ {R : ℝ} {n : ℕ} {x : ℂ}, 0 < R → Recurrence.clearance c (n + 1) (5 * R) →
      ‖(quad c)^[n] x‖ ≤ R → R ≤ dist x c * ‖mulAt c x n‖) :=
  ⟨fun hR hcl hnk hin hcrit =>
      ⟨Visits.mass hinf hR hin hcrit, Visits.big_record hinf hR hcl hnk hin hcrit⟩,
   fun hR hij hcl hi hj => Visits.doubling hinf hR hij hcl hi hj,
   fun hR hcl hx => Visits.omitted_center hR hcl hx⟩

/-- **Visit-scale powers and log-penalty optimization on `InfiniteReturns`:** -/
public theorem infiniteReturns_visit_scale_and_log_penalty_package
    {c : ℂ} (hinf : Renorm.InfiniteReturns c) (n : ℕ) :
    (∃ m : ℕ, n + 1 ≤ Visits.span m ∧ (10 : ℝ) ^ m ≤ 10 * Visits.penalty n ∧
      (Visits.span m) ^ 2 = 10 ^ (m * (m + 1)) ∧
      ∃ j ≤ n, (∀ i < j, ‖critical j c‖ < ‖critical i c‖) ∧
        ‖critical j c‖ < 2 * 10 ^ m * ‖critical n c‖ ∧
        1 ≤ 32 * 10 ^ m * ‖critical n c‖ * ‖dyn c j‖ ∧
        1 ≤ 16 * 10 ^ m * ‖dyn c (j + 1)‖) := by
  obtain ⟨m, hspan, hpen⟩ := Visits.optimize n
  exact ⟨m, hspan, hpen, Visits.span_sq m, Visits.previous hinf hspan⟩

/-- **Marked cluster `Grouped` prefix, length, and slowdown package:** -/
public theorem visit_cluster_grouped_slow_and_prefix_package
    {c x : ℂ} {j n : ℕ} {r : ℝ}
    (h : Marked.Grouped c x j n r)
    (u : ‖(quad c)^[j] x‖ ^ 2 ≤ 3 * r ^ 2)
    (k : r * ‖mulAt c x j‖ ≤ 10 ^ 6) :
    Marked.Prefix c x j r ∧
    dist ((quad c)^[j + 1] x) x * ‖mulAt c x j‖ ≤ 10 ^ 8 * r ∧
    j + (j + 1) ≤ n ∧
    10 ^ 24 * ‖(quad c)^[j] ((quad c)^[j + 1] x)‖ ^ 2 ≤
      r ^ 2 + 10 ^ 24 * ‖(quad c)^[j] x‖ ^ 2 ∧
    r * ‖mulAt c x j‖ ≤ 16 :=
  ⟨h.initial u, h.close k, h.length u k, h.next u k, h.slow u k⟩

/-- **Window-visit compression, distortion, and next-mark package:** -/
public theorem visit_compression_distortion_and_next_mark_package
    {W : Renorm.Window} {s : ℂ} {m : ℕ} (v : Renorm.Visits W s m) :
    W.reach s m < 1 / 4 ∧
    ((m : ℝ) + 1) * W.reach s m ≤ 1 / 400 ∧
    W.reach s m ≤ 1 / 400 ∧
    (∀ (k i : ℕ), i ≤ m →
      (1 - 4 * (i + 1) * W.reach s m) * ‖W.V s i‖ * ‖W.centralVisit s m k‖ ^ 2 ≤
        W.spread s m k i) ∧
    ‖W.V s m‖ * W.reach s m ≤ 21 / 10 ∧
    ‖Renorm.mark (W.param s) (W.q * (m + 1)) 1‖ ≤ 21 / 10 :=
  ⟨v.quarter, v.compressed, v.small, fun k _ hi => v.distortion k hi, v.scale, v.next_mark⟩

/-- **Exponential window-visit spine separation and flat-map lower Lipschitz bound:** -/
public theorem visit_growth_exponential_spine_separation
    {W : Renorm.Window} {m : ℕ} {s w : ℂ}
    (p : W.Visit m s) (r : W.Visit m w) (g : W.Good) (hm : 0 < m) :
    (10 / 3 : ℝ) ^ m * ‖s - w‖ ≤ 2 * ‖W.spine s 0 (m + 1) - W.spine w 0 (m + 1)‖ ∧
    (∀ {t x y : ℂ}, ‖t‖ ≤ 3 → ‖x‖ ≤ 12 → ‖y‖ ≤ 12 →
      499 / 500 * ‖x - y‖ ≤ ‖W.flat t x - W.flat t y‖) :=
  ⟨p.separation r g hm, fun ht hx hy => g.reverse ht hx hy⟩

end
end MandelbrotArea.Periods.QuadTransferVisitRecordsDistortionClusterBridge
