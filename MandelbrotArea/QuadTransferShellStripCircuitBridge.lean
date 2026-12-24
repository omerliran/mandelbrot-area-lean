module

public import MandelbrotArea.QuadTransferPrefixRayHorizonBridge
public import MandelbrotArea.SurgeryShellCoverage
public import MandelbrotArea.SurgeryStripCoverage
public import MandelbrotArea.SurgeryCircuitCoverage
public import MandelbrotArea.SurgeryShiftBridgeCoverage
public import MandelbrotArea.SurgeryPrefixPackingCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Shell, Strip, Radial-Circuit, Shift-Bridge, and Prefix-Packing Bridges (Pass 42)

This module completes the `Surgery*Coverage` family by bridging its final five prebuilt leaves
into the Pass 31–41 `closest c n` + `Contacts.Deep` framework:

1. **Closest-Center Shell Reduced Lower Bound (`SurgeryShellCoverage`):**
   - `closest_shell_reduced_lower_of_not_ample`: eliminates `H = closest c n` in
     `Surgery.Shell.obstruction`.
   - `infiniteReturns_closest_shell_reduced_upper_null`: planar zero-area criterion.
2. **`H, R, T`-Free Closest-Center Strip Cost Lower Bound (`SurgeryStripCoverage`):**
   - `closest_strip_cost_lower_of_not_ample`: eliminates `H = closest c n`,
     `R = 2 * proximity c n`, and `T = 2` in `Surgery.Strip.obstruction`.
   - `infiniteReturns_closest_strip_cost_upper_null`: planar zero-area criterion.
3. **Radial-Circuit, Shift-Bridge, and Prefix-Packing Zero-Area Criteria:**
   - `infiniteReturns_circuit_radial_small_dyn_null` (`SurgeryCircuitCoverage`).
   - `infiniteReturns_shift_bridge_moving_null` (`SurgeryShiftBridgeCoverage`).
   - `infiniteReturns_prefix_packing_bounded_dyn_null` (`SurgeryPrefixPackingCoverage`).
4. **Master Pass 42 Fusion:**
   - `pass42_master_not_ample_bundle`: fuses Shell, Strip, Radial-Circuit, Prefix-Packing,
     and `pass41_master_not_ample_bundle`.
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

/-! ### 1. Closest-Center Shell Reduced Lower Bound -/

/-- Eliminates `H = closest c n` in `Surgery.Shell.obstruction`: on
`c ∉ attracting ∧ ¬Ample c`, for any `C ≥ 1` and `B > 0`, eventually at every
`Low c C (n + 1)` scale,
`B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 < Surgery.Shell.reduced c (n + 1) C (proximity c n)`. -/
public theorem closest_shell_reduced_lower_of_not_ample
    {c : ℂ} {C B : ℝ} (hnotAtt : c ∉ attracting) (hC : 1 ≤ C) (hnotA : ¬Ample c) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 <
        Surgery.Shell.reduced c (n + 1) C (proximity c n) := by
  have hShift := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Shell.obstruction hnotAtt hC hnotA hB)
  filter_upwards [hShift] with n hS hLow
  exact hS hLow (closest c n) (closest_nearest_succ c n)

/-- Planar zero-area criterion for `InfiniteReturns c` violating
`closest_shell_reduced_lower_of_not_ample` infinitely often. -/
public theorem infiniteReturns_closest_shell_reduced_upper_null
    {C B : ℝ} (hC : 1 ≤ C) (hB : 0 < B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧
        Surgery.Shell.reduced c (n + 1) C (proximity c n) ≤
          B * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hLow, hle⟩, hEv⟩ :=
    (hc.2.and_eventually
      (closest_shell_reduced_lower_of_not_ample hc.1.exceptional_mem.2 hC hna hB)).exists
  exact hle.not_gt (hEv hLow)

/-! ### 2. `H, R, T`-Free Closest-Center Strip Cost Lower Bound -/

/-- Eliminates `H = closest c n`, `R = 2 * proximity c n`, and `T = 2` in
`Surgery.Strip.obstruction`: on `c ∉ attracting ∧ ¬Ample c`, for any `C ≥ 1` and `B : ℝ`,
eventually at every `Low c C (n + 1)` scale,
`Surgery.Crowd.times (n + 1) (closest c n) * (B + Real.log (Surgery.Crowd.times (n + 1) (closest c n))) < Surgery.Strip.cost c (n + 1) C (2 * proximity c n) 2`. -/
public theorem closest_strip_cost_lower_of_not_ample
    {c : ℂ} {C B : ℝ} (hnotAtt : c ∉ attracting) (hC : 1 ≤ C) (hnotA : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) →
      Surgery.Crowd.times (n + 1) (closest c n) *
          (B + Real.log (Surgery.Crowd.times (n + 1) (closest c n))) <
        Surgery.Strip.cost c (n + 1) C (2 * proximity c n) 2 := by
  have hShift := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Strip.obstruction hnotAtt hC hnotA B)
  filter_upwards [hShift] with n hS hLow
  have hp : 0 < proximity c n := proximity_pos hnotAtt n
  exact hS hLow (closest c n) (2 * proximity c n) 2 (closest_nearest_succ c n)
    (by norm_num) le_rfl
    (by change 2 * proximity c n ≤ 2 * (2 * proximity c n - proximity c n); linarith)
    (by linarith)

/-- Planar zero-area criterion for `InfiniteReturns c` violating
`closest_strip_cost_lower_of_not_ample` infinitely often. -/
public theorem infiniteReturns_closest_strip_cost_upper_null
    {C B : ℝ} (hC : 1 ≤ C) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧
        Surgery.Strip.cost c (n + 1) C (2 * proximity c n) 2 ≤
          Surgery.Crowd.times (n + 1) (closest c n) *
            (B + Real.log (Surgery.Crowd.times (n + 1) (closest c n)))} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hLow, hle⟩, hEv⟩ :=
    (hc.2.and_eventually
      (closest_strip_cost_lower_of_not_ample (B := B) hc.1.exceptional_mem.2 hC hna)).exists
  exact hle.not_gt (hEv hLow)

/-! ### 3. Radial-Circuit, Shift-Bridge, and Prefix-Packing Zero-Area Criteria -/

/-- Planar zero-area criterion from `Surgery.Circuit.radial_coverage`. -/
public theorem infiniteReturns_circuit_radial_small_dyn_null
    {C B : ℝ} {m : ℕ} (hC : 1 ≤ C) (hB : 1 ≤ B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c C n ∧
        Cluster.mass n (Surgery.Barrier.roots c n B) ≤ m ∧
        (12 * Surgery.Circuit.scale m n) ^ m * ‖dyn c n‖ < B} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.Circuit.radial_coverage hc.1.exceptional_mem.2 hC hB hc.2⟩

/-- Planar zero-area criterion from `Surgery.ShiftBridge.coverage`. -/
public theorem infiniteReturns_shift_bridge_moving_null
    {δ B T A : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hT : 1 ≤ T) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ∃ (a : ℂ) (R : ℝ) (i j : ℕ) (W : ℂ → ℂ),
        Surgery.ShiftBridge.ReturnAt c a R δ B i j n W ∧
        Surgery.ShiftBridge.Flat c i j A ∧
        Surgery.ShiftBridge.Moving c W i T} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.ShiftBridge.coverage hc.1.exceptional_mem.2 hδ hB hT A hc.2⟩

/-- Planar zero-area criterion from `Surgery.PrefixPacking.coverage`. -/
public theorem infiniteReturns_prefix_packing_bounded_dyn_null
    {δ B A : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hA : 1 ≤ A) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ m : ℕ in atTop, δ ≤ Contacts.gain c m ∧ ∃ i j : ℕ, i + 1 + j = m ∧
        Surgery.PrefixPacking.Protected c i j B ∧
        ∀ l ≤ j, ‖dyn c m‖ ≤ A * ‖dyn c (i + 1)‖ * ‖dyn c l‖} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.PrefixPacking.coverage hc.1.exceptional_mem.2 hδ hB hA hc.2⟩

/-! ### 4. Master Pass 42 Fusion -/

/-- Master Pass 42 obstruction bundle on `InfiniteReturns c ∧ ¬Ample c`: completes the
`Surgery*Coverage` family by fusing Shell, Strip, Radial-Circuit, Prefix-Packing, and
`pass41_master_not_ample_bundle`. -/
public theorem pass42_master_not_ample_bundle
    {j q q_op N m_circ : ℕ}
    {A A_lay A_hor B_sh B_st B_circ B_pp A_pp B_pref B_ray B_ts B_bar t δ_wp A_wp T_op δ_tw δ η ε : ℝ}
    (hA : 1 ≤ A) (hAlay : 0 ≤ A_lay) (hAhor : 1 ≤ A_hor) (hBsh : 0 < B_sh)
    (hBcirc : 1 ≤ B_circ) (hBpp : 1 ≤ B_pp) (hApp : 1 ≤ A_pp) (hBpref : 0 < B_pref)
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
          B_sh * (Surgery.Crowd.times (n + 1) (closest c n)) ^ 2 <
            Surgery.Shell.reduced c (n + 1) A (proximity c n)) ∧
        (Low c A (n + 1) →
          Surgery.Crowd.times (n + 1) (closest c n) *
              (B_st + Real.log (Surgery.Crowd.times (n + 1) (closest c n))) <
            Surgery.Strip.cost c (n + 1) A (2 * proximity c n) 2) ∧
        (Low c A n → Cluster.mass n (Surgery.Barrier.roots c n B_circ) ≤ m_circ →
          B_circ ≤ (12 * Surgery.Circuit.scale m_circ n) ^ m_circ * ‖dyn c n‖) ∧
        (δ_wp ≤ Contacts.gain c n → ∀ i k : ℕ, i + 1 + k = n →
          Surgery.PrefixPacking.Protected c i k B_pp →
          ∃ l ≤ k, A_pp * ‖dyn c (i + 1)‖ * ‖dyn c l‖ < ‖dyn c n‖) ∧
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
  obtain ⟨B, hB, hP41⟩ :=
    pass41_master_not_ample_bundle (j := j) (q := q) (q_op := q_op) (N := N)
      hA hAlay hAhor hBpref hBray hBts hBbar ht hδwp hAwp hTop hqop hδtw0 hδtw1 hδ hη0 hη1 hε hN
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  obtain ⟨hAng, hEv41⟩ := hP41 hinf hnotA
  refine ⟨hAng, ?_⟩
  filter_upwards
    [closest_shell_reduced_lower_of_not_ample hinf.exceptional_mem.2 hA hnotA hBsh,
     closest_strip_cost_lower_of_not_ample (B := B_st) hinf.exceptional_mem.2 hA hnotA,
     Surgery.Circuit.radial_obstruction hinf.exceptional_mem.2 hnotA hA hBcirc m_circ,
     Surgery.PrefixPacking.obstruction hinf.exceptional_mem.2 hnotA hδwp hBpp hApp,
     hEv41] with n hSh hSt hCirc hPP ⟨hPref, hRay, hHor, hLay, hOP, hTw, hTS, hBar, hWP, h36⟩
  exact ⟨hSh, hSt, hCirc, hPP, hPref, hRay, hHor, hLay, hOP, hTw, hTS, hBar, hWP, h36⟩

end
end MandelbrotArea.Periods
