module

public import MandelbrotArea.QuadTransferClusterDiameterBridge
public import MandelbrotArea.RescaleCircuitCoverage
public import MandelbrotArea.SurgeryWholeProductCoverage
public import MandelbrotArea.SurgeryBarrierCoverage
public import MandelbrotArea.SurgeryTwoScaleCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Whole-Product, Two-Scale, Barrier, and 8D-Circuit Cluster Bridges (Pass 37)

This module bridges four previously unbridged prebuilt `*Coverage` leaves into the
`Contacts.Deep` + Pass 31–36 framework:

1. **Unfiltered Closest-Center Two-Scale Burden Lower Bound (`SurgeryTwoScaleCoverage`):**
   - `closest_nearest_succ`: `Cluster.Nearest c (n + 1) (closest c n)`.
   - `closest_two_scale_burden_lower_of_not_ample`: eliminates `H, R, T` via `H = closest c n`,
     `R = 2 * proximity c n`, `T = 2`, proving on `c ∉ attracting ∧ ¬Ample c` that for every
     `B ≥ 1`, eventually for ALL `n : ℕ`:
     `B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 < 8 * Surgery.Prefix.burden c (n + 1) 1 (2 * proximity c n)`.
   - `infiniteReturns_closest_two_scale_burden_upper_null`: planar zero-area criterion.
2. **`zeros`-Free Whole-Product Orbit Separation (`SurgeryWholeProductCoverage`):**
   - `whole_product_orbit_separation_of_not_ample`: eliminates `∀ y ∈ zeros c n` via
     `zero_mem_zeros` and `‖c‖ ≤ 2` on `M`, proving on `c ∈ exceptional ∧ ¬Ample c` that
     eventually whenever `‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n`, there exist `i + j < n`
     with `A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < ‖dyn c n‖`.
   - `infiniteReturns_whole_product_no_separation_null`: planar zero-area criterion.
3. **Sharpened `8 * D`-Clear Circuit → `ClusterPath.surrounds` (`RescaleCircuitCoverage`):**
   - `deep_circuit_excluded_forces_cluster_crosses_or_island_of_not_ample`: tightens Pass 36's
     `9 * D` / `54 / η` barrier constant to `8 * D` / `48 / η` via `Circuit.excluded`.
4. **Barrier Log-Drop Criterion & Master Pass 37 Fusion (`SurgeryBarrierCoverage`):**
   - `infiniteReturns_barrier_log_drop_violation_null`: planar zero-area criterion from
     `Surgery.Barrier.obstruction`.
   - `pass37_master_not_ample_bundle`: fuses the unfiltered Two-Scale burden lower bound,
     Barrier log-drop growth, `zeros`-free Whole-Product orbit separation, and Pass 36's
     `closure centers`-free closest-center crossing-or-island + Pass 31–32 `T`-free cubic bundle.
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

/-! ### 1. Unfiltered Closest-Center Two-Scale Burden Lower Bound -/

/-- `closest c n` satisfies `Cluster.Nearest c (n + 1) (closest c n)`. -/
public lemma closest_nearest_succ (c : ℂ) (n : ℕ) :
    Cluster.Nearest c (n + 1) (closest c n) :=
  closest_spec c n

/-- Eliminating `H, R, T` in `Surgery.TwoScale.obstruction` via `H = closest c n`,
`R = 2 * proximity c n`, `T = 2`: on `c ∉ attracting ∧ ¬Ample c`, for every `B ≥ 1`,
eventually for ALL `n : ℕ`,
`B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 < 8 * Surgery.Prefix.burden c (n + 1) 1 (2 * proximity c n)`. -/
public theorem closest_two_scale_burden_lower_of_not_ample
    {c : ℂ} {B : ℝ} (hnotAtt : c ∉ attracting) (hnotA : ¬Ample c) (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 <
        8 * Surgery.Prefix.burden c (n + 1) 1 (2 * proximity c n) := by
  have hObs := Surgery.TwoScale.obstruction hnotAtt hB hnotA
  have hShift : ∀ᶠ n : ℕ in atTop,
      ∀ (H : ↑components) (R T : ℝ), Cluster.Nearest c (n + 1) H →
        0 < R → 1 ≤ T → R ≤ 2 * dist c (central H).val →
        R ≤ T * (R - dist c (central H).val) →
        B * (Surgery.Crowd.times (n + 1) H) ^ 2 < T ^ 3 * Surgery.Prefix.burden c (n + 1) 1 R :=
    (tendsto_add_atTop_nat 1).eventually hObs
  filter_upwards [hShift] with n hN
  have hp : 0 < proximity c n := proximity_pos hnotAtt n
  have hres := hN (closest c n) (2 * proximity c n) 2
    (closest_nearest_succ c n)
    (by linarith)
    (by norm_num)
    le_rfl
    (by change 2 * proximity c n ≤ 2 * (2 * proximity c n - proximity c n); linarith)
  have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
  simpa only [h8] using hres

/-- Planar zero-area criterion for `InfiniteReturns c` violating the unfiltered closest-center
Two-Scale burden lower bound infinitely often. -/
public theorem infiniteReturns_closest_two_scale_burden_upper_null
    {B : ℝ} (hB : 1 ≤ B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop,
        8 * Surgery.Prefix.burden c (n + 1) 1 (2 * proximity c n) ≤
          B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, hle, hlt⟩ :=
    (hc.2.and_eventually
      (closest_two_scale_burden_lower_of_not_ample hc.1.exceptional_mem.2 hna hB)).exists
  exact hle.not_gt hlt

/-! ### 2. `zeros`-Free Whole-Product Orbit Separation -/

/-- Eliminating `∀ y ∈ zeros c n` in `Surgery.WholeProduct.obstruction` via `zero_mem_zeros`
and `‖c‖ ≤ 2` on `c ∈ M`: on `c ∈ exceptional ∧ ¬Ample c`, for any `δ, A, B > 0`,
eventually whenever `‖dyn c (n + 1)‖ ≤ B` and `δ ≤ Contacts.gain c n`, there exist `i + j < n`
with `A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < ‖dyn c n‖`. -/
public theorem whole_product_orbit_separation_of_not_ample
    {c : ℂ} {δ A B : ℝ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c)
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B → δ ≤ Contacts.gain c n →
      ∃ i j : ℕ, i + j < n ∧ A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < ‖dyn c n‖ := by
  have h2A : 0 < 2 * A := by positivity
  filter_upwards [Surgery.WholeProduct.obstruction hexc hnotA hδ h2A hB] with n hW
  intro hDyn hGain
  obtain ⟨i, j, hij, hAll⟩ := hW hDyn hGain
  have h0 := hAll 0 (zero_mem_zeros c n)
  rw [dist_zero_left] at h0
  have hc2 : ‖c‖ ≤ 2 := critical_bound hexc.1 0
  have hle : ‖c‖ * ‖dyn c n‖ ≤ 2 * ‖dyn c n‖ :=
    mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
  exact ⟨i, j, hij, by linarith⟩

/-- Planar zero-area criterion for `InfiniteReturns c` failing the `zeros`-free whole-product
orbit separation infinitely often at `‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n` scales. -/
public theorem infiniteReturns_whole_product_no_separation_null
    {δ A B : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
        ∀ i j : ℕ, i + j < n → ‖dyn c n‖ ≤ A * (‖critical j c‖ ^ 2 * ‖dyn c i‖)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hNo⟩, hEv⟩ :=
    (hc.2.and_eventually
      (whole_product_orbit_separation_of_not_ample hc.1.exceptional_mem hna hδ hA hB)).exists
  obtain ⟨i, j, hij, hlt⟩ := hEv hDyn hGain
  exact (hNo i j hij).not_gt hlt

/-! ### 3. Sharpened `8 * D`-Clear Circuit → `ClusterPath.surrounds` -/

/-- Tightens Pass 36's `Circuit.window` (`9 * D` / `54 / η`) bridge to `Circuit.excluded`
(`8 * D` / `48 / η`), yielding the same `closure centers`-free closest-center crossing-or-island
dichotomy directly from `RescaleCircuitCoverage.excluded`. -/
public theorem deep_circuit_excluded_forces_cluster_crosses_or_island_of_not_ample
    {A η : ℝ} (hA : 1 ≤ A) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        Crosses (prior (n + 1)) (central (closest c n)).val 0
            (2 * proximity c n) (η * proximity c n) ∨
          ball c ((1 - η / 2) * proximity c n) ⊆
            solid (island (prior (n + 1))
              (closedBall (central (closest c n)).val 0) (η * proximity c n / 2)) := by
  let L : ℝ := 48 / η
  have hL : 1 ≤ L := by
    rw [le_div_iff₀ hη0]
    linarith
  obtain ⟨B, hB, hExcl⟩ := Circuit.excluded hL hA
  refine ⟨B, hB, fun {c} hnotAtt hnotA ↦ ?_⟩
  filter_upwards [hExcl hnotAtt hnotA] with n hE
  intro hDeep hDyn
  have hp : 0 < proximity c n := proximity_pos hnotAtt n
  have hε : 0 < η * proximity c n := mul_pos hη0 hp
  have hrd : (0 : ℝ) + η * proximity c n ≤ proximity c n := by nlinarith
  have hdR : proximity c n ≤ 2 * proximity c n := by linarith
  have hsep : ∀ z ∈ prior (n + 1), proximity c n - 0 ≤ dist z c := by
    rintro z ⟨j, hj, hzj⟩
    rw [sub_zero]
    by_contra hlt
    exact gap_clear c n z (mem_ball.mpr (not_le.mp hlt)) j hj hzj
  have hres : Crosses (prior (n + 1)) (central (closest c n)).val 0
        (2 * proximity c n) (η * proximity c n) ∨
      ball c (proximity c n - 0 - η * proximity c n / 2) ⊆
        solid (island (prior (n + 1))
          (closedBall (central (closest c n)).val 0) (η * proximity c n / 2)) := by
    refine ClusterPath.surrounds hε le_rfl hrd hdR rfl hsep ?_
    intro S hcomp hconn hcS hsub hfar haS
    let D : ℝ := η * proximity c n / 16
    have hD : 0 < D := by positivity
    have hRd : 2 * proximity c n + proximity c n ≤ L * D := by
      have heq : L * D = 3 * proximity c n := by
        dsimp only [L, D]
        field_simp [hη0.ne']
        ring
      linarith
    have hSsub : S ⊆ closedBall c (L * D) := hsub.trans (closedBall_subset_closedBall hRd)
    have hclr : ∀ y ∈ S, clear y (8 * D) (n + 1) := by
      intro y hy w hw j hj hzero
      have hlt : dist w y < 8 * D := mem_ball.mp hw
      have hge : η * proximity c n / 2 ≤ dist y w := hfar y hy w ⟨j, hj, hzero⟩
      rw [dist_comm] at hge
      have heq : 8 * D = η * proximity c n / 2 := by dsimp only [D]; ring
      linarith
    obtain ⟨i, hi, hhit⟩ := closest_center_mem_prior_succ c n
    exact hE hDyn hDeep hD hcomp hconn hcS hSsub hclr _ haS i (Nat.lt_succ_iff.mp hi) hhit
  have hrad : proximity c n - 0 - η * proximity c n / 2 = (1 - η / 2) * proximity c n := by ring
  simpa only [hrad] using hres

/-! ### 4. Barrier Log-Drop Criterion & Master Pass 37 Fusion -/

/-- Planar zero-area criterion for `InfiniteReturns c` violating the Barrier log-drop bound
`t * Real.log (B / ‖dyn c n‖) ≤ 2 * Surgery.Barrier.total c n B` infinitely often. -/
public theorem infiniteReturns_barrier_log_drop_violation_null
    {t B : ℝ} (ht : 0 < t) (hB : 0 < B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c n‖ < B ∧
        2 * Surgery.Barrier.total c n B < t * Real.log (B / ‖dyn c n‖)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hd, hlt⟩, hEv⟩ :=
    (hc.2.and_eventually
      (Surgery.Barrier.obstruction hc.1.exceptional_mem.2 hna ht hB)).exists
  exact hlt.not_ge (hEv hd)

/-- Master Pass 37 obstruction bundle on `InfiniteReturns c ∧ ¬Ample c`: fuses
(1) the unfiltered closest-center Two-Scale burden lower bound,
(2) the Barrier log-drop growth bound,
(3) the `zeros`-free Whole-Product orbit separation bound, and
(4) Pass 36's `closure centers`-free closest-center crossing-or-island + Pass 31–32 `T`-free
return and multiple-index cubic signed-prefix smallness. -/
public theorem pass37_master_not_ample_bundle
    {j : ℕ} {A B_ts B_bar t δ_wp A_wp δ η ε : ℝ}
    (hA : 1 ≤ A) (hBts : 1 ≤ B_ts) (hBbar : 0 < B_bar) (ht : 0 < t)
    (hδwp : 0 < δ_wp) (hAwp : 0 < A_wp) (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop,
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
  obtain ⟨B, hB, hP36⟩ :=
    deep_closest_center_cluster_and_cubic_bundle_of_not_ample (j := j) hA hδ hη0 hη1 hε
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  filter_upwards
    [closest_two_scale_burden_lower_of_not_ample hinf.exceptional_mem.2 hnotA hBts,
     Surgery.Barrier.obstruction hinf.exceptional_mem.2 hnotA ht hBbar,
     whole_product_orbit_separation_of_not_ample hinf.exceptional_mem hnotA hδwp hAwp hApos,
     hP36 hinf hnotA] with n hTS hBar hWP h36
  exact ⟨hTS, hBar, hWP, h36⟩

end
end MandelbrotArea.Periods
