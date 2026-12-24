module

public import MandelbrotArea.QuadTransferOptimalProductSingleDeepBridge
public import MandelbrotArea.SurgeryCascadeCoverage
public import MandelbrotArea.SurgeryLayerObstruction
public import MandelbrotArea.SurgeryCompanionAlternative
public import MandelbrotArea.SurgeryParabolaAlternative
public import MandelbrotArea.SurgeryPressureCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Automatic Layer-Size, Cascade, Companion, Parabola, and Pressure Bridges (Pass 40)

This module bridges five previously unbridged prebuilt `Surgery*` coverage/obstruction/alternative
leaves into the Pass 31–39 framework:

1. **`Wide`-Free Closest-Center Layer Size Lower Bound (`SurgeryLayerObstruction`):**
   - `closest_layer_automatic_size_lower_of_not_ample`: eliminates both `H` (via
     `H = closest c n`, `closest_nearest_succ`) and `Wide` (via `Surgery.Layer.automatic`) in
     `Surgery.Layer.obstruction`, proving on `c ∉ attracting ∧ ¬Ample c` that eventually at every
     `Low c C (n + 1)` scale and every `R` satisfying the explicit `10^36` / `10^18 * log`
     thresholds, `A * Surgery.Layer.ballMass (n + 1) (closest c n) (proximity c n) A < Surgery.Layer.size c (n + 1) R`.
   - `infiniteReturns_closest_layer_size_upper_null`: planar zero-area criterion.
2. **Unconditional Closest-Center Companion & Parabola Alternatives:**
   - `closest_companion_alternative` (`SurgeryCompanionAlternative`).
   - `closest_parabola_area_or_step` (`SurgeryParabolaAlternative`).
3. **Cascade & Pressure Zero-Area Criteria:**
   - `infiniteReturns_cascade_only_null` (`SurgeryCascadeCoverage`).
   - `infiniteReturns_pressure_covered_null` & `infiniteReturns_pressure_disk_covered_null`
     (`SurgeryPressureCoverage`).
4. **Master Pass 40 Fusion:**
   - `pass40_master_not_ample_bundle`: fuses `closest_layer_automatic_size_lower_of_not_ample`
     with `pass39_master_not_ample_bundle`.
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

/-! ### 1. `Wide`-Free Closest-Center Layer Size Lower Bound -/

/-- Eliminates both `H = closest c n` and `Wide` in `Surgery.Layer.obstruction` via
`closest_nearest_succ` and `Surgery.Layer.automatic`: on `c ∉ attracting ∧ ¬Ample c`,
for any `C ≥ 1` and `A ≥ 0`, eventually at every `Low c C (n + 1)` scale and every `R`
above the explicit `10^36` / `10^18 * log` thresholds,
`A * Surgery.Layer.ballMass (n + 1) (closest c n) (proximity c n) A < Surgery.Layer.size c (n + 1) R`. -/
public theorem closest_layer_automatic_size_lower_of_not_ample
    {c : ℂ} {C A : ℝ} (hnotAtt : c ∉ attracting) (hC : 1 ≤ C) (hnotA : ¬Ample c) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, Low c C (n + 1) → ∀ R : ℝ,
      10 ^ 36 * proximity c n ≤ R →
      10 ^ 18 * proximity c n * Real.log ((((n + 1 : ℕ) : ℝ) + 1) ^ 3 * C) ≤
        R * Surgery.Crowd.times (n + 1) (closest c n) →
      A * Surgery.Layer.ballMass (n + 1) (closest c n) (proximity c n) A <
        Surgery.Layer.size c (n + 1) R := by
  have hShift := (tendsto_add_atTop_nat 1).eventually
    (Surgery.Layer.obstruction hnotAtt hC hnotA hA)
  filter_upwards [hShift] with n hL hLow R hR1 hR2
  have hWide := Surgery.Layer.automatic hnotAtt (closest_nearest_succ c n) hR1 hR2
  exact hL hLow (closest c n) (closest_nearest_succ c n) R hWide

/-- Planar zero-area criterion for `InfiniteReturns c` violating the `Wide`-free closest-center
Layer size lower bound infinitely often at `Low c C (n + 1)` scales. -/
public theorem infiniteReturns_closest_layer_size_upper_null
    {C A : ℝ} (hC : 1 ≤ C) (hA : 0 ≤ A) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, Low c C (n + 1) ∧ ∃ R : ℝ,
        10 ^ 36 * proximity c n ≤ R ∧
        10 ^ 18 * proximity c n * Real.log ((((n + 1 : ℕ) : ℝ) + 1) ^ 3 * C) ≤
          R * Surgery.Crowd.times (n + 1) (closest c n) ∧
        Surgery.Layer.size c (n + 1) R ≤
          A * Surgery.Layer.ballMass (n + 1) (closest c n) (proximity c n) A} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hLow, R, hR1, hR2, hle⟩, hEv⟩ :=
    (hc.2.and_eventually
      (closest_layer_automatic_size_lower_of_not_ample
        hc.1.exceptional_mem.2 hC hna hA)).exists
  exact hle.not_gt (hEv hLow R hR1 hR2)

/-! ### 2. Unconditional Closest-Center Companion & Parabola Alternatives -/

/-- Unconditional on `c ∉ attracting`: specializes `Surgery.Companion.alternative` to
`H = closest c n`. -/
public theorem closest_companion_alternative :
    ∃ A : ℝ, 0 < A ∧ ∀ c : ℂ, c ∉ attracting → ∀ n : ℕ,
      (∃ G : ↑components, G ≠ closest c n ∧ period G ≤ period (closest c n) ∧
        dist (central G).val (central (closest c n)).val * jac (closest c n) < A) ∨
      ∃ G : ↑components,
        dist (central (closest c n)).val (central G).val * jac (closest c n) ≤ 4 ∧
        dist c (central G).val + 1 / (32768 * jac (closest c n)) ≤ proximity c n ∧
        period G ≤ 8 * 10 ^ 20 * period (closest c n) := by
  obtain ⟨A, hA, hAlt⟩ := Surgery.Companion.alternative
  exact ⟨A, hA, fun c hc n ↦ hAlt c hc (closest c n)⟩

/-- Unconditional on `c ∉ attracting`: specializes `Surgery.Parabola.area_or_step` to
`H = closest c n`. -/
public theorem closest_parabola_area_or_step
    {c : ℂ} (hnotAtt : c ∉ attracting) (n : ℕ) {T : ℝ} (hT : 0 < T) :
    T ^ 2 * π ≤ 2 * volume.real (closest c n).val ∨
      ∃ G : ↑components, Surgery.Parabola.Step c (closest c n) G T :=
  Surgery.Parabola.area_or_step hnotAtt (closest c n) hT

/-! ### 3. Cascade & Pressure Zero-Area Criteria -/

/-- Planar zero-area criterion from `Surgery.Cascade.coverage`. -/
public theorem infiniteReturns_cascade_only_null
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ p : ℕ in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
        Cluster.Nearest c p H ∧ m < p ∧ Low c A (p + m) ∧
        Surgery.Younger.Only c H δ m} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.Cascade.coverage hc.1.exceptional_mem hA hδ hc.2⟩

/-- Planar zero-area criterion from `Surgery.Pressure.coverage`. -/
public theorem infiniteReturns_pressure_covered_null
    {B : ℝ} (hB : 1 ≤ B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ∃ (H : ↑components) (R T t : ℝ),
        Surgery.TwoScale.Path c n H R T ∧
        Surgery.RayProduct.offset H ≤ t ∧ t ≤ Surgery.Parabola.reach n H ∧
        2 * t ≤ dist c (central H).val ∧
        T ^ 3 * Surgery.Prefix.burden c n 1 R * t ≤
          B * Surgery.Parabola.reach n H *
            (Surgery.Pressure.strength c n H R t + Surgery.Crowd.times n H)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.Pressure.coverage hc.1.exceptional_mem.2 hB hc.2⟩

/-- Planar zero-area criterion from `Surgery.Pressure.disk_coverage`. -/
public theorem infiniteReturns_pressure_disk_covered_null
    {B : ℝ} (hB : 1 ≤ B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ∃ (H : ↑components) (R T t : ℝ),
        Surgery.TwoScale.Path c n H R T ∧
        Surgery.RayProduct.offset H ≤ t ∧ t ≤ Surgery.Parabola.reach n H ∧
        2 * t ≤ dist c (central H).val ∧
        t + dist c (central H).val ≤ R ∧
        T ^ 3 * Surgery.Prefix.burden c n 1 R * t ≤
          B * Surgery.Parabola.reach n H *
            Surgery.Strip.weight (central H).val (Surgery.Prefix.complete n H) t} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.Pressure.disk_coverage hc.1.exceptional_mem.2 hB hc.2⟩

/-! ### 4. Master Pass 40 Fusion -/

/-- Master Pass 40 obstruction bundle on `InfiniteReturns c ∧ ¬Ample c`: fuses
`closest_layer_automatic_size_lower_of_not_ample` with `pass39_master_not_ample_bundle`. -/
public theorem pass40_master_not_ample_bundle
    {j q q_op N : ℕ} {A A_lay B_ts B_bar t δ_wp A_wp T_op δ_tw δ η ε : ℝ}
    (hA : 1 ≤ A) (hAlay : 0 ≤ A_lay) (hBts : 1 ≤ B_ts) (hBbar : 0 < B_bar) (ht : 0 < t)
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
  obtain ⟨B, hB, hP39⟩ :=
    pass39_master_not_ample_bundle (j := j) (q := q) (q_op := q_op) (N := N)
      hA hBts hBbar ht hδwp hAwp hTop hqop hδtw0 hδtw1 hδ hη0 hη1 hε hN
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  obtain ⟨hAng, hEv39⟩ := hP39 hinf hnotA
  refine ⟨hAng, ?_⟩
  filter_upwards
    [closest_layer_automatic_size_lower_of_not_ample
       hinf.exceptional_mem.2 hA hnotA hAlay,
     hEv39] with n hLay ⟨hOP, hTw, hTS, hBar, hWP, h36⟩
  exact ⟨hLay, hOP, hTw, hTS, hBar, hWP, h36⟩

end
end MandelbrotArea.Periods
