module

public import MandelbrotArea.QuadTransferWholeProductTwoScaleBridge
public import MandelbrotArea.SurgeryWindowsCoverage
public import MandelbrotArea.SurgeryTwiceCoverage
public import MandelbrotArea.SurgeryBlocksCoverage
public import MandelbrotArea.SurgeryApproachCoverage
public import MandelbrotArea.SurgeryAngularObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Windows, Twice-Gap, Blocks, Approach, and Angular Obstruction Bridges (Pass 38)

This module bridges five previously unbridged prebuilt `Surgery*` coverage/obstruction
leaves into the Pass 31–37 `Contacts.Deep` + closest-center framework:

1. **Closest-Center `Twice.old` Dyadic `¬Low` Gap (`SurgeryTwiceCoverage`):**
   - `closest_twice_old_no_low_gap_of_not_ample`: eliminates `H` in `Surgery.Twice.old` via
     `H = closest c n` (`closest_nearest_succ`), proving on `c ∉ attracting ∧ ¬Ample c` that
     eventually at every `Low c A (n + 1)` scale, any `≤ q`-cover of
     `ball c ((1 + δ) * proximity c n)` forces an old component `G` (`2 * period G < n + 1`)
     whose entire dyadic window `[period G, 2 * period G]` has `¬Low c A i`.
   - `infiniteReturns_closest_twice_covered_without_gap_null`: planar zero-area criterion.
2. **Closest-Center `Windows.old` (`SurgeryWindowsCoverage`):**
   - `closest_windows_old_component_of_not_ample`: specializes `Surgery.Windows.old` at
     `n + 1` and `H = closest c n`.
3. **Blocks, Approach, and Angular Zero-Area Criteria:**
   - `infiniteReturns_blocks_comparable_shield_null` (`SurgeryBlocksCoverage`).
   - `infiniteReturns_approach_successive_null` (`SurgeryApproachCoverage`).
   - `infiniteReturns_angular_sparse_cell_null` (`SurgeryAngularObstruction`).
4. **Unconditional `Low c C (n + 1)` Frequency & Master Pass 38 Bundle:**
   - `frequent_low_succ_of_infiniteReturns`: lifts `frequent_low` to `n + 1`.
   - `pass38_master_not_ample_bundle`: fuses `closest_twice_old_no_low_gap_of_not_ample`,
     `Surgery.Angular.obstruction`, and `pass37_master_not_ample_bundle`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real BigOperators

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Renorm.Recurrence
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Span.Circuit
open Renorm.Visits.Rescaling.Span.ClusterPath

/-! ### 1. Closest-Center `Twice.old` Dyadic `¬Low` Gap & `Windows.old` -/

/-- Specializes `Surgery.Twice.old` at `n + 1` and `H = closest c n`: on
`c ∉ attracting ∧ ¬Ample c`, eventually at every `Low c A (n + 1)` scale, any `≤ q`-cover
of `ball c ((1 + δ) * proximity c n)` forces an old component `G` with `2 * period G < n + 1`,
`dist c (central G).val < (1 + δ) * proximity c n`, and a complete `¬Low c A` dyadic gap
`∀ i, period G ≤ i → i ≤ 2 * period G → ¬Low c A i`. -/
public theorem closest_twice_old_no_low_gap_of_not_ample
    {c : ℂ} {A δ : ℝ} {q : ℕ}
    (hnotAtt : c ∉ attracting) (hnotA : ¬Ample c) (hA : 0 < A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Low c A (n + 1) →
      ∀ I : Finset ↑components, I.card ≤ q →
        Surgery.Windows.Covers c (n + 1) ((1 + δ) * proximity c n) I →
        ∃ G : ↑components, 2 * period G < n + 1 ∧
          dist c (central G).val < (1 + δ) * proximity c n ∧
          ∀ i, period G ≤ i → i ≤ 2 * period G → ¬Low c A i := by
  have hShift := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Twice.old hnotAtt hnotA hA hδ0 hδ1 q)
  filter_upwards [hShift] with n hT hLow I hcard hCov
  exact hT hLow (closest c n) (closest_nearest_succ c n) I hcard hCov

/-- Planar zero-area criterion for `InfiniteReturns c` having infinitely many
`Low c A (n + 1)` scales with a `≤ q`-cover of `ball c ((1 + δ) * proximity c n)` and no
`¬Low c A`-gapped old component `G`. -/
public theorem infiniteReturns_closest_twice_covered_without_gap_null
    {A δ : ℝ} {q : ℕ} (hA : 0 < A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c A (n + 1) ∧
        ∃ I : Finset ↑components, I.card ≤ q ∧
          Surgery.Windows.Covers c (n + 1) ((1 + δ) * proximity c n) I ∧
          ∀ G : ↑components, 2 * period G < n + 1 →
            dist c (central G).val < (1 + δ) * proximity c n →
            ∃ i, period G ≤ i ∧ i ≤ 2 * period G ∧ Low c A i} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hLow, I, hcard, hCov, hNoGap⟩, hEv⟩ :=
    (hc.2.and_eventually
      (closest_twice_old_no_low_gap_of_not_ample
        hc.1.exceptional_mem.2 hna hA hδ0 hδ1 (q := q))).exists
  obtain ⟨G, hper, hdist, hGap⟩ := hEv hLow I hcard hCov
  obtain ⟨i, hi1, hi2, hLowi⟩ := hNoGap G hper hdist
  exact hGap i hi1 hi2 hLowi

/-- Specializes `Surgery.Windows.old` at `n + 1` and `H = closest c n`: on
`c ∈ exceptional ∧ ¬Ample c`, eventually at every `Low c A (n + 1)` scale, any `≤ q`-cover
of `ball c ((1 + δ) * proximity c n)` forces an old component `G` with `2 * period G ≤ n + 1`
and `dist c (central G).val < (1 + δ) * proximity c n`. -/
public theorem closest_windows_old_component_of_not_ample
    {c : ℂ} {A δ : ℝ} {q : ℕ}
    (hexc : c ∈ exceptional) (hnotA : ¬Ample c) (hA : 1 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Low c A (n + 1) →
      ∀ I : Finset ↑components, I.card ≤ q →
        Surgery.Windows.Covers c (n + 1) ((1 + δ) * proximity c n) I →
        ∃ G : ↑components, 2 * period G ≤ n + 1 ∧
          dist c (central G).val < (1 + δ) * proximity c n := by
  have hShift := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Windows.old hexc hnotA hA hδ0 hδ1 q)
  filter_upwards [hShift] with n hW hLow I hcard hCov
  exact hW hLow (closest c n) (closest_nearest_succ c n) I hcard hCov

/-! ### 2. Blocks, Approach, and Angular Zero-Area Criteria -/

/-- Planar zero-area criterion from `Surgery.Blocks.coverage`. -/
public theorem infiniteReturns_blocks_comparable_shield_null
    {δ A B K : ℝ} {ℓ q : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 < A) (hB : 1 ≤ B) (hK : 1 ≤ K) (hℓ : 0 < ℓ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ i : ℕ in atTop, ∃ (H : ↑components) (m : ℕ), period H = i ∧ Low c A (i + m) ∧
        Surgery.OneBranch.Stage c H m δ ∧ Surgery.OneBranch.Comparable c H m δ K q ∧
        Surgery.FiniteSheet.Shield c H (m / ℓ) B} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.Blocks.coverage hc.1.exceptional_mem hδ0 hδ1 hA hB hK hℓ q hc.2⟩

/-- Planar zero-area criterion from `Surgery.Approach.successive`: the set of
`InfiniteReturns c` admitting an injective sequence of components `U j` with
`Surgery.Approach.Encounter c (U j) (K * (j + 1))` has zero planar area. -/
public theorem infiniteReturns_approach_successive_null
    {K : ℝ} (hK : 0 < K) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ U : ℕ → ↑components, Injective U ∧
        ∀ j : ℕ, Surgery.Approach.Encounter c (U j) (K * ((j : ℝ) + 1))} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  obtain ⟨U, hInj, hEnc⟩ := hc.2
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.Approach.successive hc.1.exceptional_mem.2 hK hInj hEnc⟩

/-- Planar zero-area criterion from `Surgery.Angular.obstruction`: the set of
`InfiniteReturns c` with arbitrarily small `D > 0` scales where `Low c C n`,
`64 * N^3 * costSum ≤ (Layer.mass)^2`, and some unit direction `x` has
`32 * N * cellMass ≤ Layer.mass` has zero planar area. -/
public theorem infiniteReturns_angular_sparse_cell_null
    {C : ℝ} {N : ℕ} (hC : 1 ≤ C) (hN : 0 < N) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (D R : ℝ) (J : Finset ↑components) (x : ℂ),
        Low c C n ∧ D ≤ δ ∧ D ≤ R ∧ J ⊆ Surgery.Circuit.near c n D ∧ J.Nonempty ∧
        64 * (N : ℝ) ^ 3 * Surgery.Energy.costSum c C n R D J ≤
          (Surgery.Layer.mass n J) ^ 2 ∧
        ‖x‖ = 1 ∧
        32 * (N : ℝ) * Surgery.Angular.cellMass c n D J N x ≤ Surgery.Layer.mass n J} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨δ, hδ, hObs⟩ := Surgery.Angular.obstruction hc.1.exceptional_mem.2 hC hna hN
  obtain ⟨n, D, R, J, x, hLow, hDδ, hDR, hJsub, hJne, hCost, hx, hCell⟩ := hc.2 δ hδ
  exact hCell.not_gt (hObs n hLow D hDδ R hDR J hJsub hJne hCost x hx)

/-! ### 3. Unconditional `Low c C (n + 1)` Frequency & Master Pass 38 Bundle -/

/-- Unconditional on every `InfiniteReturns c`: there exists a universal `C ≥ 1` such that
`Low c C (n + 1)` holds for infinitely many `n : ℕ`. -/
public theorem frequent_low_succ_of_infiniteReturns :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℂ, InfiniteReturns c → ∃ᶠ n : ℕ in atTop, Low c C (n + 1) := by
  obtain ⟨C, hC, hFreq⟩ := frequent_low
  refine ⟨C, hC, fun c hinf ↦ frequently_atTop.mpr fun N ↦ ?_⟩
  obtain ⟨m, hm, hLow⟩ := frequently_atTop.mp (hFreq c hinf) (N + 1)
  exact ⟨m - 1, by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩

/-- Master Pass 38 obstruction bundle on `InfiniteReturns c ∧ ¬Ample c`: fuses
(1) `closest_twice_old_no_low_gap_of_not_ample`,
(2) `Surgery.Angular.obstruction`, and
(3) `pass37_master_not_ample_bundle` (Two-Scale + Barrier + Whole-Product + Pass 36 cluster +
Pass 31–32 `T`-free cubic). -/
public theorem pass38_master_not_ample_bundle
    {j q N : ℕ} {A B_ts B_bar t δ_wp A_wp δ_tw δ η ε : ℝ}
    (hA : 1 ≤ A) (hBts : 1 ≤ B_ts) (hBbar : 0 < B_bar) (ht : 0 < t)
    (hδwp : 0 < δ_wp) (hAwp : 0 < A_wp) (hδtw0 : 0 < δ_tw) (hδtw1 : δ_tw ≤ 1)
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) (hN : 0 < N) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      (∃ δ_ang : ℝ, 0 < δ_ang ∧ ∀ n, Low c A n → ∀ D, D ≤ δ_ang → ∀ R, D ≤ R →
        ∀ J, J ⊆ Surgery.Circuit.near c n D → J.Nonempty →
          64 * (N : ℝ) ^ 3 * Surgery.Energy.costSum c A n R D J ≤
            (Surgery.Layer.mass n J) ^ 2 →
          ∀ x : ℂ, ‖x‖ = 1 →
            Surgery.Layer.mass n J < 32 * (N : ℝ) * Surgery.Angular.cellMass c n D J N x) ∧
      ∀ᶠ n : ℕ in atTop,
        (Low c A (n + 1) →
          ∀ I : Finset ↑components, I.card ≤ q →
            Surgery.Windows.Covers c (n + 1) ((1 + δ_tw) * proximity c n) I →
            ∃ G : ↑components, 2 * period G < n + 1 ∧
              dist c (central G).val < (1 + δ_tw) * proximity c n ∧
              ∀ i, period G ≤ i → i ≤ 2 * period G → ¬Low c A i) ∧
        (B_ts * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 <
          8 * Surgery.Prefix.burden c (n + 1) 1 (2 * proximity c n)) ∧
        (‖dyn c n‖ < B_bar →
          t * Real.log (B_bar / ‖dyn c n‖) ≤ 2 * Surgery.Barrier.total c n B_bar) ∧
        (‖dyn c (n + 1)‖ ≤ A → δ_wp ≤ Contacts.gain c n →
          ∃ i k : ℕ, i + k < n ∧ A_wp * (‖critical k c‖ ^ 2 * ‖dyn c i‖) < ‖dyn c n‖) ∧
        (Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          (Crosses (prior (n + 1)) (central (closest c n)).val 0
              (2 * proximity c n) (η * proximity c n) ∨
            ball c ((1 - η / 2) * proximity c n) ⊆
              solid (island (prior (n + 1))
                (closedBall (central (closest c n)).val 0) (η * proximity c n / 2))) ∧
          ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2 ≤ ε ∧
          ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
              ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε) := by
  obtain ⟨B, hB, hP37⟩ :=
    pass37_master_not_ample_bundle (j := j) hA hBts hBbar ht hδwp hAwp hδ hη0 hη1 hε
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  refine ⟨Surgery.Angular.obstruction hinf.exceptional_mem.2 hA hnotA hN, ?_⟩
  filter_upwards
    [closest_twice_old_no_low_gap_of_not_ample
       hinf.exceptional_mem.2 hnotA hApos hδtw0 hδtw1 (q := q),
     hP37 hinf hnotA] with n hTw ⟨hTS, hBar, hWP, h36⟩
  exact ⟨hTw, hTS, hBar, hWP, h36⟩

end
end MandelbrotArea.Periods
