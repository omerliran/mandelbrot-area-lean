module

public import MandelbrotArea.QuadTransferLayerCascadePressureBridge
public import MandelbrotArea.SurgeryCrowdCoverage
public import MandelbrotArea.SurgeryPrefixCoverage
public import MandelbrotArea.SurgeryRayProductCoverage
public import MandelbrotArea.SurgeryHorizonCoverage
public import MandelbrotArea.SurgeryFringeCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Prefix, Ray-Product, Horizon, Crowd, and Fringe Bridges (Pass 41)

This module bridges five previously unbridged prebuilt `Surgery*` coverage/obstruction leaves
into the Pass 31–40 `closest c n` + `Contacts.Deep` framework:

1. **`H, R, T`-Free Closest-Center Prefix Strip Weight Lower Bound (`SurgeryPrefixCoverage`):**
   - `closest_prefix_strip_weight_lower_of_not_ample`: eliminates `H = closest c n`,
     `R = 2 * proximity c n`, and `T = 2` in `Surgery.Prefix.many`.
   - `infiniteReturns_closest_prefix_strip_weight_upper_null`: planar zero-area criterion.
2. **`Low`-Free Closest-Center Ray-Product Growth (`SurgeryRayProductCoverage`):**
   - `closest_ray_product_growing_of_not_ample`: eliminates `H = closest c n` in both
     `Surgery.RayProduct.many` and `Surgery.RayProduct.growing`.
   - `infiniteReturns_closest_ray_product_bounded_weight_null`: planar zero-area criterion.
3. **Closest-Center Horizon Charge-or-Young Dichotomy (`SurgeryHorizonCoverage`):**
   - `closest_horizon_charge_or_young_of_not_ample`: eliminates `H = closest c n` in
     `Surgery.Horizon.obstruction`.
   - `infiniteReturns_closest_horizon_neither_charge_nor_young_null`: planar zero-area criterion.
4. **Crowd & Fringe Zero-Area Criteria + Master Pass 41 Fusion:**
   - `infiniteReturns_crowd_bounded_window_null` (`SurgeryCrowdCoverage`).
   - `infiniteReturns_fringe_local_accessible_null` (`SurgeryFringeCoverage`).
   - `pass41_master_not_ample_bundle`: fuses Prefix, Ray-Product, Horizon, and Pass 40.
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

/-! ### 1. `H, R, T`-Free Closest-Center Prefix Strip Weight Lower Bound -/

/-- Eliminates `H = closest c n`, `R = 2 * proximity c n`, and `T = 2` in
`Surgery.Prefix.many`: on `c ∉ attracting ∧ ¬Ample c`, for any `C ≥ 1` and `B > 0`,
eventually at every `Low c C (n + 1)` scale with `10^34 ≤ Surgery.Crowd.times (n + 1) (closest c n)`
and `1 + Real.log ((((n + 1 : ℕ) : ℝ) + 1)^3 * C) ≤ B * (Surgery.Crowd.times (n + 1) (closest c n))^2`,
we have `B * (Surgery.Crowd.times (n + 1) (closest c n))^2 < Surgery.Strip.weight c (n + 1) (2 * proximity c n)`. -/
public theorem closest_prefix_strip_weight_lower_of_not_ample
    {c : ℂ} {C B : ℝ} (hnotAtt : c ∉ attracting) (hC : 1 ≤ C) (hnotA : ¬Ample c) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      10 ^ 34 ≤ Surgery.Crowd.times (n + 1) (closest c n) →
      1 + Real.log ((((n + 1 : ℕ) : ℝ) + 1) ^ 3 * C) ≤
        B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 →
      B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 <
        Surgery.Strip.weight c (n + 1) (2 * proximity c n) := by
  have hShift := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Prefix.many hnotAtt hC hnotA hB (by norm_num : (1 : ℝ) ≤ 2))
  filter_upwards [hShift] with n hP hLow hT34 hLog
  have hp : 0 < proximity c n := proximity_pos hnotAtt n
  exact hP hLow (closest c n) (2 * proximity c n) (closest_nearest_succ c n) hT34
    (by linarith) le_rfl
    (by change 2 * proximity c n ≤ 2 * (2 * proximity c n - proximity c n); linarith)
    hLog

/-- Planar zero-area criterion for `InfiniteReturns c` violating
`closest_prefix_strip_weight_lower_of_not_ample` infinitely often. -/
public theorem infiniteReturns_closest_prefix_strip_weight_upper_null
    {C B : ℝ} (hC : 1 ≤ C) (hB : 0 < B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧
        10 ^ 34 ≤ Surgery.Crowd.times (n + 1) (closest c n) ∧
        1 + Real.log ((((n + 1 : ℕ) : ℝ) + 1) ^ 3 * C) ≤
          B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 ∧
        Surgery.Strip.weight c (n + 1) (2 * proximity c n) ≤
          B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hLow, hT34, hLog, hle⟩, hEv⟩ :=
    (hc.2.and_eventually
      (closest_prefix_strip_weight_lower_of_not_ample
        hc.1.exceptional_mem.2 hC hna hB)).exists
  exact hle.not_gt (hEv hLow hT34 hLog)

/-! ### 2. `Low`-Free Closest-Center Ray-Product Growth -/

/-- Eliminates `H = closest c n` in both `Surgery.RayProduct.many` and
`Surgery.RayProduct.growing` (no `Low` hypothesis needed): on `c ∉ attracting ∧ ¬Ample c`,
for any `B ≥ 1`, eventually whenever `10^34 ≤ Surgery.Crowd.times (n + 1) (closest c n)`,
both the neighborhood times-sum and RayProduct weight outgrow `B * times^2` and `B * times`. -/
public theorem closest_ray_product_growing_of_not_ample
    {c : ℂ} {B : ℝ} (hnotAtt : c ∉ attracting) (hB : 1 ≤ B) (hnotA : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, 10 ^ 34 ≤ Surgery.Crowd.times (n + 1) (closest c n) →
      B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 <
        ∑ G ∈ Surgery.RayProduct.neighborhood c (closest c n)
          (Surgery.RayProduct.width (n + 1) (closest c n)),
          Surgery.Crowd.times (n + 1) G ∧
      B * Surgery.Crowd.times (n + 1) (closest c n) <
        Surgery.RayProduct.weight c (closest c n)
          (Surgery.RayProduct.width (n + 1) (closest c n)) := by
  have hM := (tendsto_add_atTop_nat 1).eventually
    (Surgery.RayProduct.many hnotAtt hB hnotA)
  have hG := (tendsto_add_atTop_nat 1).eventually
    (Surgery.RayProduct.growing hnotAtt hB hnotA)
  filter_upwards [hM, hG] with n hMn hGn hT34
  exact ⟨hMn (closest c n) (closest_nearest_succ c n) hT34,
         hGn (closest c n) (closest_nearest_succ c n) hT34⟩

/-- Planar zero-area criterion for `InfiniteReturns c` with bounded closest-center Ray-Product
weight at infinitely many `10^34 ≤ times` scales. -/
public theorem infiniteReturns_closest_ray_product_bounded_weight_null
    {B : ℝ} (hB : 1 ≤ B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, 10 ^ 34 ≤ Surgery.Crowd.times (n + 1) (closest c n) ∧
        Surgery.RayProduct.weight c (closest c n)
          (Surgery.RayProduct.width (n + 1) (closest c n)) ≤
          B * Surgery.Crowd.times (n + 1) (closest c n)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hT34, hle⟩, hEv⟩ :=
    (hc.2.and_eventually
      (closest_ray_product_growing_of_not_ample hc.1.exceptional_mem.2 hB hna)).exists
  exact hle.not_gt (hEv hT34).2

/-! ### 3. Closest-Center Horizon Charge-or-Young Dichotomy -/

/-- Eliminates `H = closest c n` in `Surgery.Horizon.obstruction`: on
`c ∉ attracting ∧ ¬Ample c`, for any `C ≥ 1` and `A ≥ 1`, eventually at every
`Low c C (n + 1)` scale, either the horizon total charge exceeds `A * times` or there is a
nearby component `V` with `A * period V < period (closest c n)`. -/
public theorem closest_horizon_charge_or_young_of_not_ample
    {c : ℂ} {C A : ℝ} (hnotAtt : c ∉ attracting) (hC : 1 ≤ C) (hA : 1 ≤ A) (hnotA : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      A * Surgery.Crowd.times (n + 1) (closest c n) <
          Surgery.Crowd.total c (n + 1) (proximity c n)
            (Surgery.Circuit.near c (n + 1)
              (2 * Surgery.Horizon.radius c C (n + 1) (closest c n))) ∨
        ∃ V : ↑components,
          dist c (central V).val ≤
            200000001 * Surgery.Horizon.radius c C (n + 1) (closest c n) ∧
          A * (period V : ℝ) < period (closest c n) := by
  have hShift := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Horizon.obstruction hnotAtt hC hA hnotA)
  filter_upwards [hShift] with n hH hLow
  exact hH hLow (closest c n) (closest_nearest_succ c n)

/-- Planar zero-area criterion for `InfiniteReturns c` violating the closest-center Horizon
charge-or-young dichotomy infinitely often at `Low c C (n + 1)` scales. -/
public theorem infiniteReturns_closest_horizon_neither_charge_nor_young_null
    {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧
        Surgery.Crowd.total c (n + 1) (proximity c n)
          (Surgery.Circuit.near c (n + 1)
            (2 * Surgery.Horizon.radius c C (n + 1) (closest c n))) ≤
          A * Surgery.Crowd.times (n + 1) (closest c n) ∧
        ∀ V : ↑components,
          dist c (central V).val ≤
            200000001 * Surgery.Horizon.radius c C (n + 1) (closest c n) →
          (period (closest c n) : ℝ) ≤ A * (period V : ℝ)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hLow, hCh, hNoV⟩, hEv⟩ :=
    (hc.2.and_eventually
      (closest_horizon_charge_or_young_of_not_ample
        hc.1.exceptional_mem.2 hC hA hna)).exists
  rcases hEv hLow with hgt | ⟨V, hdist, hper⟩
  · exact hCh.not_gt hgt
  · exact (hNoV V hdist).not_gt hper

/-! ### 4. Crowd & Fringe Zero-Area Criteria + Master Pass 41 Fusion -/

/-- Planar zero-area criterion from `Surgery.Crowd.coverage`. -/
public theorem infiniteReturns_crowd_bounded_window_null
    {C : ℝ} {m : ℕ} (hC : 1 ≤ C) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c C n ∧ ∃ H : ↑components,
        Surgery.Crowd.Selected c n H ∧ (Surgery.Crowd.window c C n H).card ≤ m} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.Crowd.coverage hc.1.exceptional_mem.2 hC hc.2⟩

/-- Planar zero-area criterion from `Surgery.Fringe.coverage`. -/
public theorem infiniteReturns_fringe_local_accessible_null
    {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c C n ∧ ∃ H : ↑components,
        Surgery.Fringe.Local c C A n H ∧ Surgery.Fringe.Accessible c C A n H} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.Fringe.coverage hc.1 hC hA hc.2⟩

/-- Master Pass 41 obstruction bundle on `InfiniteReturns c ∧ ¬Ample c`: fuses
`closest_prefix_strip_weight_lower_of_not_ample`, `closest_ray_product_growing_of_not_ample`,
`closest_horizon_charge_or_young_of_not_ample`, and `pass40_master_not_ample_bundle`. -/
public theorem pass41_master_not_ample_bundle
    {j q q_op N : ℕ} {A A_lay A_hor B_pref B_ray B_ts B_bar t δ_wp A_wp T_op δ_tw δ η ε : ℝ}
    (hA : 1 ≤ A) (hAlay : 0 ≤ A_lay) (hAhor : 1 ≤ A_hor) (hBpref : 0 < B_pref)
    (hBray : 1 ≤ B_ray) (hBts : 1 ≤ B_ts) (hBbar : 0 < B_bar) (ht : 0 < t)
    (hδwp : 0 < δ_wp) (hAwp : 0 < A_wp) (hTop : 1 ≤ T_op) (hqop : 0 < q_op)
    (hδtw0 : 0 < δ_tw) (hδtw1 : δ_tw ≤ 1)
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
          10 ^ 34 ≤ Surgery.Crowd.times (n + 1) (closest c n) →
          1 + Real.log ((((n + 1 : ℕ) : ℝ) + 1) ^ 3 * A) ≤
            B_pref * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 →
          B_pref * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 <
            Surgery.Strip.weight c (n + 1) (2 * proximity c n)) ∧
        (10 ^ 34 ≤ Surgery.Crowd.times (n + 1) (closest c n) →
          B_ray * Surgery.Crowd.times (n + 1) (closest c n) <
            Surgery.RayProduct.weight c (closest c n)
              (Surgery.RayProduct.width (n + 1) (closest c n))) ∧
        (Low c A (n + 1) →
          A_hor * Surgery.Crowd.times (n + 1) (closest c n) <
              Surgery.Crowd.total c (n + 1) (proximity c n)
                (Surgery.Circuit.near c (n + 1)
                  (2 * Surgery.Horizon.radius c A (n + 1) (closest c n))) ∨
            ∃ V : ↑components,
              dist c (central V).val ≤
                200000001 * Surgery.Horizon.radius c A (n + 1) (closest c n) ∧
              A_hor * (period V : ℝ) < period (closest c n)) ∧
        (Low c A (n + 1) → ∀ R : ℝ,
          10 ^ 36 * proximity c n ≤ R →
          10 ^ 18 * proximity c n * Real.log ((((n + 1 : ℕ) : ℝ) + 1) ^ 3 * A) ≤
            R * Surgery.Crowd.times (n + 1) (closest c n) →
          A_lay * Surgery.Layer.ballMass (n + 1) (closest c n) (proximity c n) A_lay <
            Surgery.Layer.size c (n + 1) R) ∧
        (‖dyn c (n + 1)‖ ≤ A → δ_wp ≤ Contacts.gain c n →
          ∃ i k : ℕ, 2 * (i + k) + 1 < n ∧
            (q_op * (k + 1) ≤ n + 1 ∨
              (i < k ∧ T_op * ‖critical k c‖ < 2 ∧
                ∀ m ≤ i, T_op * ‖critical k c‖ < ‖critical m c‖))) ∧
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
  obtain ⟨B, hB, hP40⟩ :=
    pass40_master_not_ample_bundle (j := j) (q := q) (q_op := q_op) (N := N)
      hA hAlay hBts hBbar ht hδwp hAwp hTop hqop hδtw0 hδtw1 hδ hη0 hη1 hε hN
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  obtain ⟨hAng, hEv40⟩ := hP40 hinf hnotA
  refine ⟨hAng, ?_⟩
  filter_upwards
    [closest_prefix_strip_weight_lower_of_not_ample hinf.exceptional_mem.2 hA hnotA hBpref,
     closest_ray_product_growing_of_not_ample hinf.exceptional_mem.2 hBray hnotA,
     closest_horizon_charge_or_young_of_not_ample hinf.exceptional_mem.2 hA hAhor hnotA,
     hEv40] with n hPref hRay hHor ⟨hLay, hOP, hTw, hTS, hBar, hWP, h36⟩
  exact ⟨hPref, fun h ↦ (hRay h).2, hHor, hLay, hOP, hTw, hTS, hBar, hWP, h36⟩

end
end MandelbrotArea.Periods
