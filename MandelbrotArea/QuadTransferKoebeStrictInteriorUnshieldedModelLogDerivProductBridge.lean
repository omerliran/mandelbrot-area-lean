module

public import MandelbrotArea.QuadTransferKoebeBoundaryClusterModelProductLiftBridge
public import MandelbrotArea.SurgeryProductFlatReturn
public import MandelbrotArea.SurgeryProductFlatScaled
public import MandelbrotArea.SurgeryProductCopyAlternative
public import MandelbrotArea.SurgeryProductCopyScan
public import MandelbrotArea.SurgeryProductLeapAlternative
public import MandelbrotArea.SurgeryProductLeapRecord
public import MandelbrotArea.SurgeryProductLeapScan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Pass 169: Cell 1 Unconditional `¬Gap.Shielded` + `¬Gap.Guided` + `Contacts.gain` Floor + `ProductLeap.record` Firing, Cells 4–5 `Span.Powers.model` Log-Derivative & Transversality Collapse, and Universal 7-Module `ProductFlat` / `ProductCopy` / `ProductLeap` Lock

Building directly on Pass 168 (`QuadTransferKoebeBoundaryClusterModelProductLiftBridge.lean`,
`cf440e8`), this module exploits all seven previously unused prebuilt non-`Missing` `SurgeryProduct*`
modules (`SurgeryProductFlatReturn`, `SurgeryProductFlatScaled`, `SurgeryProductCopyAlternative`,
`SurgeryProductCopyScan`, `SurgeryProductLeapAlternative`, `SurgeryProductLeapRecord`, and
`SurgeryProductLeapScan`) together with two structural interactions across the remaining open cells:

1. **Original Theorem 1 (`strictInteriorMacroscopicWindowPeer_unshielded_and_product_leap_lock` — Cell 1):**
   At every active strict-interior macroscopic window `(U k, r k)` with margin `ε > 0`, setting
   `n = period (U k) - 1` and `a = (central (U k)).val`, we prove:
   - `dist c a = Contacts.proximity c n`,
   - `¬Span.ClusterPath.Diameter c a n ε'` for every `ε' : ℝ` (because `prior n` is completely
     disjoint from `ball a (8 * r k) ⊇ closedBall a (2 * proximity c n)`), and
   - `min ε 1 ≤ Contacts.gain c n` (for `2 ≤ period (U k)`).
   Combining this with Pass 168's `RemainingBoundaryClusterLock` (`RescaleClusterTest.nearest`),
   `Gap.Guided.shielded`, and `Surgery.ProductLeap.record` yields on Cell 1:
   - **Unconditional Unshielding:** for every `B ≥ 1`, eventually `¬Gap.Shielded c (period (U k) - 1) B`
     along all active strict-interior scales (forcing precritical-root crowding
     `∃ i ≤ n, ∃ x, (quad c)^[i] x = 0 ∧ B * dist x c < ‖critical n c‖ ^ 2`),
   - **Unconditional `Gap.Guided` Exclusion:** for every `η ∈ (0, 1)`, eventually
     `∀ m L, ¬Gap.Guided c m (period (U k) - 1) L η`,
   - **Unconditional `Contacts.gain` Floor:** eventually `min ε 1 ≤ Contacts.gain c (period (U k) - 1)`,
   - **Unconditional `ProductLeap.record` Firing:** for every `q > 0` and `B ≥ 32`, eventually at
     every active scale `n = period (U k) - 1` and every `j < n`, there exists `r ≤ j` with
     `‖critical r c‖ ≤ C * ‖critical j c‖` and `q * (r + 1) ≤ n + 1 ∨ Burst c n r q B`.

2. **Original Theorem 2 (`hidden_model_log_deriv_and_transversality_collapse_lock` — Cells 4–5 `Periods.hidden`):**
   Using `Periods.dyn_succ` (`dyn t (n + 1) = 2 * Span.Powers.model n t`),
   `Periods.derivative_ratio`, and the exact logarithmic-derivative identity
   `deriv (fun x => dyn x (n + 1)) t / dyn t (n + 1) = ∑ j ∈ Finset.range (n + 1), deriv (critical j) t / critical j t`
   on the center-free disk `ball c R₀`, upgrades Pass 168's `HiddenModelProductRuleCollapseLock`
   whenever `Span.Powers.model n c` approaches any `y ∈ closure centers \ centers` (automatically
   `y ≠ 0`) with `0 < ε < ‖y‖`, uniformly on `closedBall c (R₀ / (2 * (1 + δ)))`:
   - `‖dyn t (n + 1) - 2 * y‖ < 2 * ε` and `2 * (‖y‖ - ε) ≤ ‖dyn t (n + 1)‖`,
   - `‖deriv (fun x => dyn x (n + 1)) t‖ ≤ 8 * (1 + δ) * ε / R₀`,
   - `‖∑ j ∈ Finset.range (n + 1), deriv (critical j) t / critical j t‖ ≤ (4 * (1 + δ) * ε / R₀) / (‖y‖ - ε)`,
   - `‖deriv (fun x => dyn x n) t * critical n t + (dyn t n) ^ 2 * ∑ j ∈ Finset.range (n + 1), (dyn t j)⁻¹‖ ≤ 4 * (1 + δ) * ε / R₀`.

3. **Original Theorem 3 (`not_ample_product_flat_copy_leap_lock` — All 5 Open Cells):**
   Unconditionally bridges all 7 prebuilt `SurgeryProduct*` modules (`ProductFlat.alternative`,
   `ProductFlat.scaled`, `ProductCopy.alternative`, `ProductCopy.half`, `ProductCopy.scan`,
   `ProductLeap.alternative`, `ProductLeap.record`, `ProductLeap.scan`) into
   `ProductFlatCopyLeapLock c` across all 5 open cells.

4. **Original Theorem 4 (`volume_infiniteReturns_eq_zero_iff_fivefold_strict_interior_unshielded_model_log_deriv_product_cells`):**
   Upgrades Pass 168's exact 5-cell equivalence with all three Pass 169 locks.
-/

namespace MandelbrotArea.QuadTransferKoebeStrictInteriorUnshieldedModelLogDerivProductBridge

open MeasureTheory Filter Set Metric
open scoped Topology
open MandelbrotArea
open MandelbrotArea.Schottky
open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.Renorm.Expansion
open MandelbrotArea.Periods.Renorm.Envelope
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Renorm.Visits.Rescaling
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Ramified
open MandelbrotArea.Periods.Ramified.Landing
open MandelbrotArea.Periods.Ramified.Landing.FullPull
open MandelbrotArea.QuadTransferDropTwinMinimalDescentBridge
open MandelbrotArea.QuadTransferFixedScaleMicroscopicSatelliteBridge
open MandelbrotArea.QuadTransferMicroscopicCascadeRigidityBridge
open MandelbrotArea.QuadTransferMandatoryShellEscapeBridge
open MandelbrotArea.QuadTransferDyadicKoebeChainBridge
open MandelbrotArea.QuadTransferKoebeDensityNullBridge
open MandelbrotArea.QuadTransferKoebeMultiScalePerturbBridge
open MandelbrotArea.QuadTransferKoebeWindowShellSplitBridge
open MandelbrotArea.QuadTransferKoebeCauchyHarnackPeerBridge
open MandelbrotArea.QuadTransferKoebeGainMarginBridge
open MandelbrotArea.QuadTransferKoebeStrictInteriorShellBridge
open MandelbrotArea.QuadTransferKoebeHiddenShellPrefixBridge
open MandelbrotArea.QuadTransferKoebeHiddenMarginBarrierBridge
open MandelbrotArea.QuadTransferKoebeHiddenCubicHarnackBridge
open MandelbrotArea.QuadTransferKoebeHiddenMatchedCarveRingBridge
open MandelbrotArea.QuadTransferKoebeHiddenNormalFamilyCircuitBridge
open MandelbrotArea.QuadTransferKoebeHiddenHarnackSchottkyCollapseBridge
open MandelbrotArea.QuadTransferKoebeHiddenRecordFactorTwiceBridge
open MandelbrotArea.QuadTransferKoebeHiddenPowerOmissionCrowdFreeBridge
open MandelbrotArea.QuadTransferKoebeTwiceMarginFloorPowerBarrierBridge
open MandelbrotArea.QuadTransferKoebeBunchDynBlowupNearestPowerSampleBridge
open MandelbrotArea.QuadTransferKoebeHiddenModelRigiditySurgeryFoldBridge
open MandelbrotArea.QuadTransferKoebeBoundaryClusterModelProductLiftBridge

/-- Helper: distinct hyperbolic components of period `≤ period U` lie at distance `≥ 8 * R`
from `central U` whenever `Punctures.Shape.Window U R` holds. -/
private lemma window_separates_le_period_centers'' {U W : ↑components} {R : ℝ}
    (hw : Punctures.Shape.Window U R) (hper : period W ≤ period U) (hne : W ≠ U) :
    8 * R ≤ dist (central W).val (central U).val := by
  by_contra hlt
  push Not at hlt
  have hW_in : (central W).val ∈ ball (central U).val (8 * R) := Metric.mem_ball.mpr hlt
  rcases lt_or_eq_of_le hper with hltp | heqp
  · have hcl0 : clear (central U).val (8 * R) (period U - 1 - 0) := by
      simpa [Nat.sub_zero] using hw.free
    have hge := Ramified.smaller_dist_offset hcl0 (by omega : period W + 0 < period U)
    exact (Metric.mem_ball.mp hW_in).not_ge hge
  · have hcritW : critical (period U - 1) (central W).val = 0 := by
      rw [← heqp]
      exact (central_hit W).hit
    have hEq := hw.only (central W).val hW_in hcritW
    have hsep := (distinct_components_center_separation hne).1
    rw [hEq, dist_self] at hsep
    have h1 : 0 < 1 / (4 * jac U) := div_pos one_pos (by linarith [jac_pos U])
    have h2 : 0 < 1 / (4 * jac W) := div_pos one_pos (by linarith [jac_pos W])
    linarith

/-- Helper (Cell 1): At any strict-interior macroscopic window `(H, R)` around `c ∉ attracting`
with margin `ε > 0`, setting `n = period H - 1` and `a = (central H).val`:
1. `dist c a = Contacts.proximity c n`,
2. `¬Span.ClusterPath.Diameter c a n ε'` for every `ε' : ℝ`, and
3. if `2 ≤ period H`, then `min ε 1 ≤ Contacts.gain c n`. -/
public theorem strictInterior_proximity_not_diameter_and_gain
    {c : ℂ} {H : ↑components} {ε R : ℝ}
    (hout : c ∉ attracting) (hε : 0 < ε) (hR : 0 < R)
    (hwin : Punctures.Shape.Window H R)
    (hdist : dist c (central H).val ≤ (4 / (1 + ε)) * R) :
    dist c (central H).val = Contacts.proximity c (period H - 1) ∧
    (∀ ε' : ℝ, ¬Span.ClusterPath.Diameter c (central H).val (period H - 1) ε') ∧
    (2 ≤ period H → min ε 1 ≤ Contacts.gain c (period H - 1)) := by
  set n : ℕ := period H - 1
  set a : ℂ := (central H).val
  have hper_pos : 0 < period H := period_pos H
  have hsucc : n + 1 = period H := Nat.sub_add_cancel hper_pos
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hdist_lt : dist c a < 4 * R := by
    have hlt : 4 / (1 + ε) < 4 := by
      rw [div_lt_iff₀ h1ε]
      linarith
    calc dist c a ≤ (4 / (1 + ε)) * R := hdist
      _ < 4 * R := mul_lt_mul_of_pos_right hlt hR
  have hprox_eq : dist c a = Contacts.proximity c n := by
    have hle : Contacts.proximity c n ≤ dist c a :=
      (Contacts.closest_spec c n).2 H (by omega)
    have hge : dist c a ≤ Contacts.proximity c n := by
      set V := Contacts.closest c n
      by_cases hVH : V = H
      · simp [Contacts.proximity, V, hVH, a]
      · have hperV : period V ≤ period H := by
          have hV : period V ≤ n + 1 := (Contacts.closest_spec c n).1
          exact hV.trans hsucc.le
        have hsep : 8 * R ≤ dist (central V).val a :=
          window_separates_le_period_centers'' hwin hperV hVH
        have htri : dist (central V).val a ≤ dist (central V).val c + dist c a :=
          dist_triangle _ c _
        rw [dist_comm (central V).val c] at htri
        have hproxV : dist c (central V).val = Contacts.proximity c n := rfl
        linarith
    exact le_antisymm hge hle
  refine ⟨hprox_eq, ?_, ?_⟩
  · intro ε' hdiam
    rcases hdiam with ⟨z, ⟨⟨j, hj, hcrit⟩, hzball⟩, _, _⟩
    rw [Metric.mem_closedBall] at hzball
    have hz8 : z ∈ ball a (8 * R) := by
      rw [Metric.mem_ball]
      linarith [hprox_eq, hdist_lt]
    exact hwin.free z hz8 j hj hcrit
  · intro hper2
    have hgap := (strictInterior_gap_and_bunch hout hε hR hwin hdist).1
    have hcl_prev : Schottky.clear c ((1 + min ε 1) * dist c a) n := by
      simpa [n] using hgap.2
    set W := Contacts.closest c (n - 1)
    have hperW : period W ≤ n := by
      have hW : period W ≤ (n - 1) + 1 := (Contacts.closest_spec c (n - 1)).1
      have hsub1 : n - 1 + 1 = n := by omega
      exact hW.trans hsub1.le
    have hperW_pos : 0 < period W := period_pos W
    have hW_not_in : (central W).val ∉ ball c ((1 + min ε 1) * dist c a) := by
      intro hmem
      exact hcl_prev (central W).val hmem (period W - 1) (by omega) (central_hit W).hit
    rw [Metric.mem_ball, not_lt, dist_comm] at hW_not_in
    have hprox_pos : 0 < Contacts.proximity c n := Contacts.proximity_pos hout n
    have hW_prox : dist c (central W).val = Contacts.proximity c (n - 1) := rfl
    rw [Contacts.gain, le_sub_iff_add_le', le_div_iff₀ hprox_pos]
    rw [dist_comm a c, dist_comm (central W).val c, hW_prox, hprox_eq] at hW_not_in
    linarith

/-- Bundled Pass 169 Cell 1 unconditional `¬Gap.Shielded`, `¬Gap.Guided`, `Contacts.gain` floor,
and `ProductLeap.record` firing lock on `StrictInteriorMacroscopicWindowPeer`. -/
@[expose] public def StrictInteriorUnshieldedProductLeapLock (c : ℂ) : Prop :=
  ∃ (ε : ℝ), 0 < ε ∧
    ∃ (U : ℕ → ↑components) (r : ℕ → ℝ),
      (∀ᶠ k in atTop, Punctures.Shape.Window (U k) (r k)) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => period (U k)) atTop atTop ∧
      (∃ᶠ k in atTop, 0 < r k ∧ dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k) ∧
      (∀ B : ℝ, 1 ≤ B →
        ∀ᶠ k in atTop,
          0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            ¬Gap.Shielded c (period (U k) - 1) B ∧
            ∃ i ≤ period (U k) - 1, ∃ x : ℂ,
              (quad c)^[i] x = 0 ∧ B * dist x c < ‖critical (period (U k) - 1) c‖ ^ 2) ∧
      (∀ η : ℝ, 0 < η → η < 1 →
        ∀ᶠ k in atTop,
          0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
            ∀ (m : ℕ) (L : ℝ), ¬Gap.Guided c m (period (U k) - 1) L η) ∧
      (∀ᶠ k in atTop,
        0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          min ε 1 ≤ Contacts.gain c (period (U k) - 1)) ∧
      (∀ {B : ℝ} {q : ℕ}, 32 ≤ B → 0 < q →
        ∃ C : ℝ, 1 ≤ C ∧
          ∀ᶠ k in atTop,
            0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
              ∀ j < period (U k) - 1,
                ∃ s ≤ j, ‖critical s c‖ ≤ C * ‖critical j c‖ ∧
                  (q * (s + 1) ≤ period (U k) ∨
                    Surgery.ProductLeap.Burst c (period (U k) - 1) s q B))

/-- Original Theorem 1 (Cell 1 — Unconditional `¬Gap.Shielded`, `¬Gap.Guided`,
`min ε 1 ≤ Contacts.gain`, and `ProductLeap.record` Firing on `StrictInteriorMacroscopicWindowPeer`):
Combines Pass 168's `RemainingBoundaryClusterLock` (`RescaleClusterTest.nearest`),
`Gap.Guided.shielded`, and `Surgery.ProductLeap.record` with strict-interior macroscopic windows. -/
public theorem strictInteriorMacroscopicWindowPeer_unshielded_and_product_leap_lock
    {c : ℂ} (hrem : c ∈ remainingBoundary) (hnotA : ¬Ample c)
    (hsi : StrictInteriorMacroscopicWindowPeer c) :
    StrictInteriorUnshieldedProductLeapLock c := by
  have hexc : c ∈ exceptional := frontier_subset hrem.1
  have hout : c ∉ attracting := hexc.2
  have hcl_lock := remainingBoundary_cluster_earlier_and_nearest_diameter_lock hrem hnotA
  obtain ⟨ε, hε, U, r, hwin, hr0, hper, hfreq⟩ := hsi
  have hper_sub : Tendsto (fun k => period (U k) - 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hper (N + 1)
    exact ⟨K, fun k hk => by have := hK k hk; omega⟩
  have hper2 : ∀ᶠ k in atTop, 2 ≤ period (U k) := hper.eventually_ge_atTop 2
  have hgain_ev : ∀ᶠ k in atTop,
      0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
        min ε 1 ≤ Contacts.gain c (period (U k) - 1) := by
    filter_upwards [hwin, hper2] with k hwk hp2 hrk hdk
    exact (strictInterior_proximity_not_diameter_and_gain hout hε hrk hwk hdk).2.2 hp2
  have hunsh : ∀ B : ℝ, 1 ≤ B →
      ∀ᶠ k in atTop,
        0 < r k → dist c (central (U k)).val ≤ (4 / (1 + ε)) * r k →
          ¬Gap.Shielded c (period (U k) - 1) B ∧
          ∃ i ≤ period (U k) - 1, ∃ x : ℂ,
            (quad c)^[i] x = 0 ∧ B * dist x c < ‖critical (period (U k) - 1) c‖ ^ 2 := by
    intro B hB
    have hnear := hcl_lock.2 hB zero_lt_one le_rfl
    have hnear_k := hper_sub.eventually hnear
    filter_upwards [hwin, hnear_k] with k hwk hnk hrk hdk
    have ⟨hprox, hnodiam, _⟩ :=
      strictInterior_proximity_not_diameter_and_gain hout hε hrk hwk hdk
    have hnot_sh : ¬Gap.Shielded c (period (U k) - 1) B := by
      intro hsh
      have hcrit : ∃ i ≤ period (U k) - 1, critical i (central (U k)).val = 0 :=
        ⟨period (U k) - 1, le_rfl, (central_hit (U k)).hit⟩
      exact hnodiam 1 (hnk hsh (central (U k)).val hcrit hprox)
    refine ⟨hnot_sh, ?_⟩
    unfold Gap.Shielded at hnot_sh
    push Not at hnot_sh
    exact hnot_sh
  refine ⟨ε, hε, U, r, hwin, hr0, hper, hfreq, hunsh, ?_, hgain_ev, ?_⟩
  · intro η hη0 hη1
    set Bη : ℝ := max 1 (4 * MandelbrotArea.Univalent.stretch (1 - η) ^ 2)
    have hBη1 : 1 ≤ Bη := le_max_left _ _
    have hBη_ge : 4 * MandelbrotArea.Univalent.stretch (1 - η) ^ 2 ≤ Bη := le_max_right _ _
    filter_upwards [hunsh Bη hBη1] with k hk hrk hdk m L hguid
    have hsh0 := hguid.shielded
    have hshB : Gap.Shielded c (period (U k) - 1) Bη := by
      intro i hi x hx
      exact (hsh0 i hi x hx).trans (mul_le_mul_of_nonneg_right hBη_ge dist_nonneg)
    exact (hk hrk hdk).1 hshB
  · intro B q hB hq
    have hδ0 : 0 < min ε 1 := lt_min hε one_pos
    obtain ⟨C, hC1, hrec⟩ := Surgery.ProductLeap.record hδ0 hB q hq
    have hrec_k := hper_sub.eventually (hrec hout hnotA)
    refine ⟨C, hC1, ?_⟩
    filter_upwards [hgain_ev, hrec_k, hper2] with k hgk hrk_ev hp2 hrk hdk j hj
    have hsub_add : period (U k) - 1 + 1 = period (U k) := by omega
    obtain ⟨s, hsj, hcrit_le, hdisj⟩ := hrk_ev (hgk hrk hdk) j hj
    rw [hsub_add] at hdisj
    exact ⟨s, hsj, hcrit_le, hdisj⟩

/-- Helper: On any center-free disk `ball c R₀`, every iterate `critical j t` and dynamical
derivative `dyn t j` is nonvanishing for every `t ∈ ball c R₀` and `j : ℕ`. -/
private lemma clear_all_critical_and_dyn_ne_zero {c : ℂ} {R₀ : ℝ}
    (hcl : ∀ k : ℕ, Schottky.clear c R₀ k) {t : ℂ} (ht : t ∈ ball c R₀) :
    ∀ j : ℕ, critical j t ≠ 0 ∧ dyn t j ≠ 0 := by
  have hcrit : ∀ j : ℕ, critical j t ≠ 0 := fun j =>
    hcl (j + 1) t ht j (Nat.lt_succ_self j)
  intro j
  refine ⟨hcrit j, ?_⟩
  induction j with
  | zero =>
    simp [dyn, orbit]
  | succ j ih =>
    rw [Periods.dyn_succ]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (hcrit j)) ih

/-- Exact logarithmic-derivative identity for `dyn · n` at any point `t` where all earlier
critical iterates are nonvanishing. -/
private lemma deriv_dyn_div_dyn_eq_sum {t : ℂ} (hcrit : ∀ j : ℕ, critical j t ≠ 0)
    (hdyn : ∀ j : ℕ, dyn t j ≠ 0) (n : ℕ) :
    deriv (fun x => dyn x n) t / dyn t n =
      ∑ j ∈ Finset.range n, deriv (critical j) t / critical j t := by
  induction n with
  | zero =>
    have hfun : (fun x : ℂ => dyn x 0) = fun _ => (1 : ℂ) := by
      funext x
      simp [dyn, orbit]
    rw [hfun, deriv_const, zero_div, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    have hfun : (fun x : ℂ => dyn x (n + 1)) = fun x => (2 : ℂ) * (critical n x * dyn x n) := by
      funext x
      rw [Periods.dyn_succ]
      ring
    have hd1 : DifferentiableAt ℂ (critical n) t :=
      ((critical_entire n).analyticAt t).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun x => dyn x n) t :=
      (dyn_analytic t n).differentiableAt
    have hder : deriv (fun x => dyn x (n + 1)) t =
        (2 : ℂ) * (deriv (critical n) t * dyn t n + critical n t * deriv (fun x => dyn x n) t) := by
      rw [hfun]
      have hmul : HasDerivAt (fun x => critical n x * dyn x n)
          (deriv (critical n) t * dyn t n + critical n t * deriv (fun x => dyn x n) t) t :=
        hd1.hasDerivAt.mul hd2.hasDerivAt
      exact (hmul.const_mul (2 : ℂ)).deriv
    rw [Finset.sum_range_succ, ← ih, hder, Periods.dyn_succ]
    have hc := hcrit n
    have hd := hdyn n
    field_simp [hc, hd]
    ring

/-- Bundled Pass 169 Cells 4–5 (`Periods.hidden`) logarithmic-derivative sum collapse and
transversality-coupled product-rule collapse for `Span.Powers.model n` near
`closure centers \ centers`. -/
@[expose] public def HiddenModelLogDerivTransversalityCollapseLock (c : ℂ) : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧
    (∀ k : ℕ, Schottky.clear c R₀ k) ∧
    (∀ n : ℕ, R₀ ≤ Contacts.proximity c n) ∧
    ∀ {A δ ε : ℝ} {y : ℂ}, 1 ≤ A → 0 < δ → 0 < ε →
      y ∈ closure (centers : Set ℂ) → y ∉ (centers : Set ℂ) → ε < ‖y‖ →
      ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧
        ∀ᶠ n in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          dist (Span.Powers.model n c) y < r →
          ∀ t ∈ closedBall c (R₀ / (2 * (1 + δ))),
            ‖dyn t (n + 1) - 2 * y‖ < 2 * ε ∧
            2 * (‖y‖ - ε) ≤ ‖dyn t (n + 1)‖ ∧
            ‖deriv (fun x => dyn x (n + 1)) t‖ ≤ 8 * (1 + δ) * ε / R₀ ∧
            ‖∑ j ∈ Finset.range (n + 1), deriv (critical j) t / critical j t‖ ≤
              (4 * (1 + δ) * ε / R₀) / (‖y‖ - ε) ∧
            ‖deriv (fun x => dyn x n) t * critical n t +
              (dyn t n) ^ 2 * ∑ j ∈ Finset.range (n + 1), (dyn t j)⁻¹‖ ≤
              4 * (1 + δ) * ε / R₀

/-- Original Theorem 2 (Cells 4–5 `Periods.hidden` — Logarithmic-Derivative Sum Collapse and
Transversality-Coupled Product-Rule Collapse for `Span.Powers.model n`):
Upgrades Pass 168's `HiddenModelProductRuleCollapseLock` via `Periods.dyn_succ`,
`Periods.derivative_ratio`, and `deriv_dyn_div_dyn_eq_sum`. -/
public theorem hidden_model_log_deriv_and_transversality_collapse_lock
    {c : ℂ} (hout : c ∉ attracting) (hnotA : ¬Ample c)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hcl : ∀ k : ℕ, Schottky.clear c R₀ k)
    (hprox₀ : ∀ n : ℕ, R₀ ≤ Contacts.proximity c n) :
    HiddenModelLogDerivTransversalityCollapseLock c := by
  obtain ⟨_, hrig, _⟩ := hidden_macroscopic_model_cauchy_constant_rigidity_lock hout hnotA hR₀ hprox₀
  refine ⟨R₀, hR₀, hcl, hprox₀, fun {A δ ε y} hA hδ hε hycl hynot hεy => ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨B, r₁, hB, hr₁, hev⟩ := hrig hA hδ hε2 hycl hynot
  set r : ℝ := min r₁ (ε / 2)
  refine ⟨B, r, hB, lt_min hr₁ hε2, ?_⟩
  filter_upwards [hev] with n hn hdeep hdyn hdist t ht
  have hdist₁ : dist (Span.Powers.model n c) y < r₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_ε2 : dist (Span.Powers.model n c) y < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have ⟨hmod_close_c, hmod_der_half⟩ := hn hdeep hdyn hdist₁ t ht
  have hmod_close : ‖Span.Powers.model n t - y‖ < ε := by
    have htri := dist_triangle (Span.Powers.model n t) (Span.Powers.model n c) y
    rw [dist_eq_norm] at htri
    linarith
  have hmod_der : ‖deriv (Span.Powers.model n) t‖ ≤ 4 * (1 + δ) * ε / R₀ := by
    have hhalf_le : 4 * (1 + δ) * (ε / 2) / R₀ ≤ 4 * (1 + δ) * ε / R₀ := by
      have hpos : 0 ≤ 4 * (1 + δ) / R₀ := by positivity
      calc 4 * (1 + δ) * (ε / 2) / R₀ = (4 * (1 + δ) / R₀) * (ε / 2) := by ring
        _ ≤ (4 * (1 + δ) / R₀) * ε := mul_le_mul_of_nonneg_left (by linarith) hpos
        _ = 4 * (1 + δ) * ε / R₀ := by ring
    exact hmod_der_half.trans hhalf_le
  have hprod_t : ‖deriv (fun x => dyn x n) t * critical n t + dyn t n * deriv (critical n) t‖ ≤
      4 * (1 + δ) * ε / R₀ := by
    have h1 : DifferentiableAt ℂ (fun x => dyn x n) t := (dyn_analytic t n).differentiableAt
    have h2 : DifferentiableAt ℂ (critical n) t := ((critical_entire n).analyticAt t).differentiableAt
    have hpm : deriv (Span.Powers.model n) t =
        deriv (fun x => dyn x n) t * critical n t + dyn t n * deriv (critical n) t := by
      change deriv (fun x => dyn x n * critical n x) t = _
      exact deriv_mul h1 h2
    rwa [← hpm]
  have ht_ball : t ∈ ball c R₀ := by
    rw [Metric.mem_closedBall] at ht
    rw [Metric.mem_ball]
    have h1δ : (1 : ℝ) < 1 + δ := by linarith
    have hlt : R₀ / (2 * (1 + δ)) < R₀ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hcrit_nz : ∀ j : ℕ, critical j t ≠ 0 := fun j =>
    (clear_all_critical_and_dyn_ne_zero hcl ht_ball j).1
  have hdyn_nz : ∀ j : ℕ, dyn t j ≠ 0 := fun j =>
    (clear_all_critical_and_dyn_ne_zero hcl ht_ball j).2
  have hdyn_eq_fun : (fun x : ℂ => dyn x (n + 1)) = fun x => (2 : ℂ) * Span.Powers.model n x := by
    funext x
    rw [Periods.dyn_succ, Span.Powers.model]
    ring
  have hdyn_eq : dyn t (n + 1) = (2 : ℂ) * Span.Powers.model n t := congrFun hdyn_eq_fun t
  have hmod_ana : DifferentiableAt ℂ (Span.Powers.model n) t :=
    (Span.Powers.model_analytic n t).differentiableAt
  have hdyn_der_eq : deriv (fun x => dyn x (n + 1)) t = (2 : ℂ) * deriv (Span.Powers.model n) t := by
    rw [hdyn_eq_fun, deriv_const_mul _ hmod_ana]
  have hclose_2 : ‖dyn t (n + 1) - 2 * y‖ < 2 * ε := by
    rw [hdyn_eq, ← mul_sub, norm_mul, Complex.norm_ofNat]
    linarith
  have hmod_lb : ‖y‖ - ε ≤ ‖Span.Powers.model n t‖ := by
    have htri := norm_sub_norm_le y (Span.Powers.model n t)
    rw [norm_sub_rev] at htri
    linarith
  have hdyn_lb : 2 * (‖y‖ - ε) ≤ ‖dyn t (n + 1)‖ := by
    rw [hdyn_eq, norm_mul, Complex.norm_ofNat]
    linarith
  have hdyn_der_ub : ‖deriv (fun x => dyn x (n + 1)) t‖ ≤ 8 * (1 + δ) * ε / R₀ := by
    rw [hdyn_der_eq, norm_mul, Complex.norm_ofNat]
    have h2 : 2 * (4 * (1 + δ) * ε / R₀) = 8 * (1 + δ) * ε / R₀ := by ring
    linarith
  have hlog_ub : ‖∑ j ∈ Finset.range (n + 1), deriv (critical j) t / critical j t‖ ≤
      (4 * (1 + δ) * ε / R₀) / (‖y‖ - ε) := by
    rw [← deriv_dyn_div_dyn_eq_sum hcrit_nz hdyn_nz (n + 1), hdyn_der_eq, hdyn_eq,
      mul_div_mul_left _ _ two_ne_zero, norm_div]
    have hyε : 0 < ‖y‖ - ε := sub_pos.mpr hεy
    have hmod_pos : 0 < ‖Span.Powers.model n t‖ := lt_of_lt_of_le hyε hmod_lb
    calc ‖deriv (Span.Powers.model n) t‖ / ‖Span.Powers.model n t‖
        ≤ (4 * (1 + δ) * ε / R₀) / ‖Span.Powers.model n t‖ :=
          div_le_div_of_nonneg_right hmod_der hmod_pos.le
      _ ≤ (4 * (1 + δ) * ε / R₀) / (‖y‖ - ε) :=
          div_le_div_of_nonneg_left (by positivity) hyε hmod_lb
  have htrans_ub : ‖deriv (fun x => dyn x n) t * critical n t +
      (dyn t n) ^ 2 * ∑ j ∈ Finset.range (n + 1), (dyn t j)⁻¹‖ ≤ 4 * (1 + δ) * ε / R₀ := by
    have hrat := Periods.derivative_ratio hdyn_nz n
    have hder_crit : deriv (critical n) t =
        dyn t n * ∑ j ∈ Finset.range (n + 1), (dyn t j)⁻¹ := by
      have hne := hdyn_nz n
      rw [← hrat]
      field_simp [hne]
    have hrew : dyn t n * deriv (critical n) t =
        (dyn t n) ^ 2 * ∑ j ∈ Finset.range (n + 1), (dyn t j)⁻¹ := by
      rw [hder_crit]
      ring
    rwa [hrew] at hprod_t
  exact ⟨hclose_2, hdyn_lb, hdyn_der_ub, hlog_ub, htrans_ub⟩

/-- Bundled Pass 169 universal 7-module `SurgeryProductFlat*` + `SurgeryProductCopy*` +
`SurgeryProductLeap*` lock on all 5 open cells. -/
@[expose] public def ProductFlatCopyLeapLock (c : ℂ) : Prop :=
  (∀ {δ A B : ℝ} {q : ℕ}, 0 < δ → 0 < A → 1 ≤ B → 0 < q →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : ℝ}, 0 < D →
      ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
        Surgery.ShortLift.Short c n q A C ∨
          ∃ i j, i < j ∧ j < n ∧ q * (j - i) ≤ n ∧
            Surgery.ShortLift.Near c n i C ∧ Surgery.ShortLift.Near c n j C ∧
            B * ‖mulAt c (critical i c) (j - i) - 1‖ < 1) ∧
  (∀ {δ A B : ℝ} {q : ℕ}, 0 < δ → 0 < A → 1 ≤ B → 0 < q →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : ℝ}, 0 < D →
      ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
        Surgery.ShortLift.Short c n q A C ∨
          ∃ k : ℕ, 0 < k ∧ q * k ≤ n ∧ ∀ r : ℝ,
            (∃ z ∈ Punctures.zeros c n, 16 * B * (C * (dist z c * ‖dyn c n‖)) ≤ r) →
            (∀ i, q * (i + 1) ≤ n → 16384 * B * r ≤ dist (critical i c) (critical n c)) →
            LocalCubic.Target.Flat c (critical n c) k r B) ∧
  (∀ {δ A H T B D : ℝ} (q : ℕ), 0 < δ → Span.scaleCost ≤ A → 2 ≤ H →
    1 ≤ T → 1 ≤ B → 0 < D → 0 < q →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ∃ i j, 2 * (i + j) + 1 < n ∧ Surgery.ResidualProduct.Short c n i j A H C ∧
          (q * (j + 1) ≤ n + 1 ∨
            (i < j ∧ (∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖) ∧
              Surgery.ProductCopy.Replica c i j B ∧ Surgery.ProductCopy.Small c n i j A))) ∧
  (∀ {δ B : ℝ} (q : ℕ), 0 < δ → 1 ≤ B → 0 < q →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j ≤ n, n + 1 < q * (j + 1) →
        ‖dyn c (j + 1)‖ ≤ B →
        ∃ r, 2 * (r + 1) ≤ j + 1 ∧ ‖critical r c‖ ≤ C * ‖critical j c‖) ∧
  (∀ {δ B : ℝ} (q : ℕ), 0 < δ → 1 ≤ B → 0 < q →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j ≤ n,
        ∃ r ≤ j, ‖critical r c‖ ≤ C * ‖critical j c‖ ∧
          (q * (r + 1) ≤ n + 1 ∨ B < ‖dyn c (r + 1)‖)) ∧
  (∀ {δ A H T B D : ℝ} (q : ℕ), 0 < δ → Span.scaleCost ≤ A → 2 ≤ H →
    1 ≤ T → 32 ≤ B → 0 < D → 0 < q →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ∃ i j, 2 * (i + j) + 1 < n ∧ Surgery.ResidualProduct.Short c n i j A H C ∧
          (q * (j + 1) ≤ n + 1 ∨
            (i < j ∧ (∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖) ∧
              Surgery.ProductCopy.Replica c i j B ∧ Surgery.ProductCopy.Small c n i j A ∧
              Surgery.ProductLeap.Burst c n j q B))) ∧
  (∀ {δ B : ℝ} (q : ℕ), 0 < δ → 32 ≤ B → 0 < q →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j < n,
        ∃ r ≤ j, ‖critical r c‖ ≤ C * ‖critical j c‖ ∧
          (q * (r + 1) ≤ n + 1 ∨ Surgery.ProductLeap.Burst c n r q B)) ∧
  (∀ {δ T B : ℝ} (q : ℕ), 0 < δ → 1 ≤ T → 1 ≤ B → 0 < q →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j ≤ n,
        ∃ r ≤ j, ‖critical r c‖ ≤ C * ‖critical j c‖ ∧
          (2 * q * (r + 1) ≤ 2 * (n + 1) ∨
            (2 * (n + 1) < 2 * q * (r + 1) ∧ Surgery.ProductLeap.Sharp c n r (2 * q) T B)))

/-- Original Theorem 3 (All 5 Open Cells — Universal 7-Module `SurgeryProductFlat*` /
`SurgeryProductCopy*` / `SurgeryProductLeap*` Lock):
Every `c ∈ exceptional` with `¬Ample c` unconditionally carries `ProductFlatCopyLeapLock c`. -/
public theorem not_ample_product_flat_copy_leap_lock
    {c : ℂ} (hexc : c ∈ exceptional) (hnotA : ¬Ample c) :
    ProductFlatCopyLeapLock c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ A B q hδ hA hB hq
    obtain ⟨C, hC1, halt⟩ := Surgery.ProductFlat.alternative hδ hA hB hq
    exact ⟨C, hC1, fun hD => halt hexc hnotA hD⟩
  · intro δ A B q hδ hA hB hq
    obtain ⟨C, hC1, hsc⟩ := Surgery.ProductFlat.scaled hδ hA hB hq
    exact ⟨C, hC1, fun hD => hsc hexc hnotA hD⟩
  · intro δ A H T B D q hδ hA hH hT hB hD hq
    obtain ⟨C, hC1, halt⟩ := Surgery.ProductCopy.alternative hδ hA hH hT hB hD q hq
    exact ⟨C, hC1, halt hexc hnotA⟩
  · intro δ B q hδ hB hq
    obtain ⟨C, hC1, hh⟩ := Surgery.ProductCopy.half hδ hB q hq
    exact ⟨C, hC1, hh hexc.2 hnotA⟩
  · intro δ B q hδ hB hq
    obtain ⟨C, hC1, hsc⟩ := Surgery.ProductCopy.scan hδ hB q hq
    exact ⟨C, hC1, hsc hexc.2 hnotA⟩
  · intro δ A H T B D q hδ hA hH hT hB hD hq
    obtain ⟨C, hC1, halt⟩ := Surgery.ProductLeap.alternative hδ hA hH hT hB hD q hq
    exact ⟨C, hC1, halt hexc hnotA⟩
  · intro δ B q hδ hB hq
    obtain ⟨C, hC1, hrec⟩ := Surgery.ProductLeap.record hδ hB q hq
    exact ⟨C, hC1, hrec hexc.2 hnotA⟩
  · intro δ T B q hδ hT hB hq
    obtain ⟨C, hC1, hsc⟩ := Surgery.ProductLeap.scan hδ hT hB q hq
    exact ⟨C, hC1, hsc hexc.2 hnotA⟩

/-- Original Theorem 4 (Upgraded Exact 5-Cell Reduction with Pass 169 Cell 1
`StrictInteriorUnshieldedProductLeapLock`, Cells 4–5
`HiddenModelLogDerivTransversalityCollapseLock`, and Universal `ProductFlatCopyLeapLock`):
Upgrades Pass 168's `volume_infiniteReturns_eq_zero_iff_fivefold_boundary_cluster_model_product_lift_cells`. -/
public theorem volume_infiniteReturns_eq_zero_iff_fivefold_strict_interior_unshielded_model_log_deriv_product_cells :
    volume {c : ℂ | Renorm.InfiniteReturns c} = 0 ↔
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c ∧ StrictInteriorUnshieldedProductLeapLock c) ∨
          BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c} = 0 ∧
      volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c} = 0 := by
  rw [volume_infiniteReturns_eq_zero_iff_fivefold_boundary_cluster_model_product_lift_cells]
  have h1 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c) ∨
          BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MacroscopicWindowPeer c ∧
        ((StrictInteriorMacroscopicWindowPeer c ∧ StrictInteriorTwiceWindowNotLowLock c ∧
            StrictInteriorBunchDynBlowupLock c ∧ StrictInteriorUnshieldedProductLeapLock c) ∨
          BoundaryHuggingMacroscopicWindowPeer c) ∧
        ThickAt exceptional c ∧ ZeroAttractingDensity c ∧
        ZeroFreeCauchyMacroWindow c ∧ MacroscopicGainMarginLock c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfs, hmw, hsplit, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp⟩
      have hexc : c ∈ exceptional := frontier_subset hrem.1
      refine ⟨hinf, hrem, hfs, hmw, ?_, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp,
        not_ample_product_flat_copy_leap_lock hexc hnotA⟩
      rcases hsplit with ⟨hsi, htw, hbu⟩ | hbh
      · exact Or.inl ⟨hsi, htw, hbu,
          strictInteriorMacroscopicWindowPeer_unshielded_and_product_leap_lock hrem hnotA hsi⟩
      · exact Or.inr hbh
    · rintro ⟨hinf, hrem, hfs, hmw, hsplit, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, _⟩
      refine ⟨hinf, hrem, hfs, hmw, ?_, hth, hzd, hzf, hgm, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp⟩
      rcases hsplit with ⟨hsi, htw, hbu, _⟩ | hbh
      · exact Or.inl ⟨hsi, htw, hbu⟩
      · exact Or.inr hbh
  have h2 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, hfs, hmw, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp⟩
      have hexc : c ∈ exceptional := frontier_subset hrem.1
      exact ⟨hinf, hrem, hfs, hmw, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp,
        not_ample_product_flat_copy_leap_lock hexc hnotA⟩
    · rintro ⟨hinf, hrem, hfs, hmw, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, _⟩
      exact ⟨hinf, hrem, hfs, hmw, hzd, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp⟩
  have h3 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ remainingBoundary ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        VanishingL2DyadicKoebeChain c ∧ MultiScaleShellCrowd c ∧
        ZeroAttractingDensity c ∧
        ¬PositiveHarmonicScoreChain c ∧ ¬PositiveMultiScaleShellArea c ∧ ¬Ample c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        RemainingBoundaryClusterLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        ProductFlatCopyLeapLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp⟩
      have hexc : c ∈ exceptional := frontier_subset hrem.1
      exact ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp,
        not_ample_product_flat_copy_leap_lock hexc hnotA⟩
    · rintro ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp, _⟩
      exact ⟨hinf, hrem, humc, hmse, hvan, hms, hzd, hnp, hnma, hnotA, hpp, hsync, hno12, hnest, hsh, hav, hmg, hta, hrf, hpb, hpw, hsw, hrbc, hcp⟩
  have h4 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        HasFixedScalePeer c ∧ MicroscopicWindowPeer c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, hfs, hmw, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, hpw, hhn, hsw, hmr, hcp, hpr⟩
      have hexc : c ∈ exceptional := interior_subset (hidden_eq ▸ hhid)
      have ⟨R₀, _, hR₀, _, _, hclR₀, hprox₀, _⟩ := hhm
      exact ⟨hinf, hhid, hfs, hmw, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, hpw, hhn, hsw, hmr, hcp, hpr,
        not_ample_product_flat_copy_leap_lock hexc hnotA,
        hidden_model_log_deriv_and_transversality_collapse_lock hexc.2 hnotA hR₀ hclR₀ hprox₀⟩
    · rintro ⟨hinf, hhid, hfs, hmw, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, hpw, hhn, hsw, hmr, hcp, hpr, _, _⟩
      exact ⟨hinf, hhid, hfs, hmw, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, hpw, hhn, hsw, hmr, hcp, hpr⟩
  have h5 :
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c} =
      {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ Periods.hidden ∧
        UniformMicroscopicCascade c ∧ MandatoryShellEscape c ∧
        ZeroAttractingDensity c ∧ ¬Ample c ∧
        Subexponential c ∧ ¬Nonrecurrent c ∧ ¬Expanding c ∧
        Ramified.Landing.FullPull.PersistentPairs c ∧
        (∃ A : ℝ, 0 < A ∧ Landing.Synchronized c A) ∧
        (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k : ℕ, Schottky.clear c R₀ k) ∧
        ¬Gap.RigidReturn.NoTwelve c ∧
        (∀ {ε T η : ℝ} (m : ℕ), 0 < ε → 1 ≤ T → 0 < η → η < 1 →
          ∀ᶠ k : ℕ in atTop, ε ≤ Contacts.gain c k →
            (∃ n L, Gap.Guided c n k L η) → Gap.Nested c k m T) ∧
        (∀ {B δ : ℝ}, 1 ≤ B → 0 < δ →
          ∀ᶠ n : ℕ in atTop, Gap.Shielded c n B → Contacts.gain c n < δ) ∧
        (∀ {B : ℝ}, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
          ∀ {y : ℂ} {n i k : ℕ}, Gap.Shielded c n B → k + i ≤ n → (quad c)^[k] y = 0 →
            δ * ‖critical n c‖ ^ 2 * ‖dyn c i‖ ≤ dist (critical i c) y) ∧
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a : ℂ, (1 + δ) * dist a c ≤ Contacts.proximity c i → Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (Contacts.proximity c i / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        (∃ R₀ η : ℝ, 0 < R₀ ∧ 0 < η ∧ η < 1 ∧
          (∀ k : ℕ, Schottky.clear c R₀ k) ∧
          (∀ i : ℕ, R₀ ≤ Contacts.proximity c i) ∧
          ∀ {δ r γ T ε : ℝ}, 0 < δ → 0 < r → 0 < γ → 1 ≤ T → 0 < ε →
            ∃ᶠ i : ℕ in atTop,
              ‖critical i c‖ < r ∧ Contacts.gain c i < γ ∧
              η ^ 3 / 256 ≤ ‖dyn c (i + 1)‖ ∧
              ∃ (m : ℕ) (b : ℝ) (Z : ℂ → ℂ),
                Gap.Guided c m i b η ∧ Pull c (Contacts.proximity c i) i Z ∧
                Gap.Matched c (Z c) i b η ∧
                dist (Z c) c ≤ (9 * (1 / η ^ 3) + 16) * ‖critical i c‖ ^ 2 ∧
                (∀ t ∈ ball c R₀, ‖Z t‖ ≤ max 2 (‖c‖ + R₀)) ∧
                (∀ t ∈ closedBall c (R₀ / 2), ‖deriv Z t‖ ≤ 2 * max 2 (‖c‖ + R₀) / R₀) ∧
                (∀ t₁ ∈ closedBall c (R₀ / 2), ∀ t₂ ∈ closedBall c (R₀ / 2),
                  ‖Z t₁ - Z t₂‖ ≤ (2 * max 2 (‖c‖ + R₀) / R₀) * ‖t₁ - t₂‖) ∧
                (∀ a ∈ closedBall c (R₀ / (1 + δ)), Z a ≠ critical (i + 1) a) ∧
                (∀ j < i, ‖critical j c‖ ≤ T * b → ε ≤ ‖dyn c (j + 1)‖ →
                  Gap.Coupled.Apart c (R₀ / (1 + δ)) (j + 1) Z)) ∧
        HiddenHarnackSchottkyLock c ∧
        HiddenRecordFactorLock c ∧
        NotAmpleTwiceLayerAngularLock c ∧
        RescaleFreeCrowdCircuitLock c ∧
        HiddenPowerOmissionQuadraticLock c ∧
        PowerBarrierFlatFreeDropOptimalLock c ∧
        HiddenPolyDynFloorFreeUnboundedLock c ∧
        PowerWindowDiskSampleApproxLock c ∧
        HiddenNearestPowerSampleLock c ∧
        SurgeryWindowsShiftBlocksWideFlatFoldLock c ∧
        HiddenModelCauchyRigidityLock c ∧
        ClusterPhaseMovingAdaptiveLiftLock c ∧
        HiddenModelProductRuleCollapseLock c ∧
        ProductFlatCopyLeapLock c ∧
        HiddenModelLogDerivTransversalityCollapseLock c} := by
    ext c
    constructor
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, hpw, hhn, hsw, hmr, hcp, hpr⟩
      have hexc : c ∈ exceptional := interior_subset (hidden_eq ▸ hhid)
      have ⟨R₀, _, hR₀, _, _, hclR₀, hprox₀, _⟩ := hhm
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, hpw, hhn, hsw, hmr, hcp, hpr,
        not_ample_product_flat_copy_leap_lock hexc hnotA,
        hidden_model_log_deriv_and_transversality_collapse_lock hexc.2 hnotA hR₀ hclR₀ hprox₀⟩
    · rintro ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, hpw, hhn, hsw, hmr, hcp, hpr, _, _⟩
      exact ⟨hinf, hhid, humc, hmse, hzd, hnotA, hsub, hnr, hne, hpp, hsync, hcl0, hno12, hnest, hsh, hav, hmg, hhm, hhnf, hhhs, hhrf, hta, hrf, hpo, hpb, hpf, hpw, hhn, hsw, hmr, hcp, hpr⟩
  rw [h1, h2, h3, h4, h5]

end MandelbrotArea.QuadTransferKoebeStrictInteriorUnshieldedModelLogDerivProductBridge
