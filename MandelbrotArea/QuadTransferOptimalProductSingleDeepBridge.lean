module

public import MandelbrotArea.QuadTransferWindowsTwiceAngularBridge
public import MandelbrotArea.SurgeryOptimalProductObstruction
public import MandelbrotArea.SurgeryOptimalProductAlternative
public import MandelbrotArea.SurgeryProductCopyAlternative
public import MandelbrotArea.SurgerySingleDeepCoverage
public import MandelbrotArea.SurgerySingleDeepPairCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optimal-Product, Product-Copy, Local-Product, and Single-Deep Bridges (Pass 39)

This module bridges five previously unbridged prebuilt `Surgery*` obstruction/alternative/coverage
leaves into the Pass 31–38 `Contacts.Deep` + closest-center framework:

1. **`zeros`-Free Optimal-Product Sharp-Return Alternative (`SurgeryOptimalProductAlternative`):**
   - `optimal_product_sharp_return_or_early_of_not_ample`: plugs `k = 0` (`critical 0 c = c`,
     `‖c‖ ≤ 2`) and `y = 0 ∈ zeros c i` (`zero_mem_zeros c i`) into
     `Surgery.OptimalProduct.alternative`, proving on `c ∈ exceptional ∧ ¬Ample c` that
     eventually at every `‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n` scale, there exist
     `2 * (i + j) + 1 < n` with either `q * (j + 1) ≤ n + 1` OR a sharp return
     `i < j ∧ T * ‖critical j c‖ < 2 ∧ ∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖`.
   - `infiniteReturns_optimal_product_no_sharp_return_or_early_null`: planar zero-area criterion.
2. **Product-Copy Replica Alternative & Local-Product Witness:**
   - `product_copy_replica_or_early_of_not_ample`: specializes `Surgery.ProductCopy.alternative`
     with `k = 0` (`T * ‖critical j c‖ < 2`).
   - `infiniteReturns_product_copy_no_replica_or_early_null`: planar zero-area criterion.
   - `infiniteReturns_local_product_no_witness_null`: planar zero-area criterion from
     `Surgery.LocalProduct.obstruction`.
3. **Single-Deep Coverage & Pair Coverage Zero-Area Criteria:**
   - `infiniteReturns_single_deep_comparable_shield_null` (`SurgerySingleDeepCoverage`).
   - `infiniteReturns_single_deep_pair_sites_null` (`SurgerySingleDeepPairCoverage`).
4. **Master Pass 39 Fusion:**
   - `pass39_master_not_ample_bundle`: fuses `optimal_product_sharp_return_or_early_of_not_ample`
     and `pass38_master_not_ample_bundle`.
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

/-! ### 1. `zeros`-Free Optimal-Product Sharp-Return Alternative -/

/-- Specializes `Surgery.OptimalProduct.alternative` via `k = 0` (`critical 0 c = c`, `‖c‖ ≤ 2`)
and `y = 0 ∈ zeros c i`: on `c ∈ exceptional ∧ ¬Ample c`, eventually at every
`‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n` scale, there exist `i, j` with
`2 * (i + j) + 1 < n` such that either `q * (j + 1) ≤ n + 1` or
`i < j ∧ T * ‖critical j c‖ < 2 ∧ ∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖`. -/
public theorem optimal_product_sharp_return_or_early_of_not_ample
    {c : ℂ} {δ T B : ℝ} {q : ℕ}
    (hexc : c ∈ exceptional) (hnotA : ¬Ample c)
    (hδ : 0 < δ) (hT : 1 ≤ T) (hB : 0 < B) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B → δ ≤ Contacts.gain c n →
      ∃ i j : ℕ, 2 * (i + j) + 1 < n ∧
        (q * (j + 1) ≤ n + 1 ∨
          (i < j ∧ T * ‖critical j c‖ < 2 ∧
            ∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖)) := by
  obtain ⟨_, _, hAlt⟩ :=
    Surgery.OptimalProduct.alternative hδ (le_rfl : Span.scaleCost ≤ Span.scaleCost)
      (le_rfl : (2 : ℝ) ≤ 2) hT hB q hq
  filter_upwards [hAlt hexc hnotA] with n hN hDyn hGain
  obtain ⟨i, j, hlt, _, hDisj⟩ := hN hDyn hGain
  refine ⟨i, j, hlt, ?_⟩
  rcases hDisj with hEarly | ⟨hij, hSharp, _⟩
  · exact Or.inl hEarly
  · have h0 : T * ‖critical j c‖ < ‖critical 0 c‖ := hSharp 0 (Nat.zero_le i)
    have hc2 : ‖critical 0 c‖ ≤ 2 := critical_bound hexc.1 0
    exact Or.inr ⟨hij, lt_of_lt_of_le h0 hc2, hSharp⟩

/-- Planar zero-area criterion for `InfiniteReturns c` violating
`optimal_product_sharp_return_or_early_of_not_ample` infinitely often at
`‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n` scales. -/
public theorem infiniteReturns_optimal_product_no_sharp_return_or_early_null
    {δ T B : ℝ} {q : ℕ} (hδ : 0 < δ) (hT : 1 ≤ T) (hB : 0 < B) (hq : 0 < q) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
        ∀ i j : ℕ, 2 * (i + j) + 1 < n →
          n + 1 < q * (j + 1) ∧
            (i < j → (∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖) →
              2 ≤ T * ‖critical j c‖)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hNo⟩, hEv⟩ :=
    (hc.2.and_eventually
      (optimal_product_sharp_return_or_early_of_not_ample
        hc.1.exceptional_mem hna hδ hT hB hq)).exists
  obtain ⟨i, j, hlt, hDisj⟩ := hEv hDyn hGain
  obtain ⟨hNotEarly, hNotSharp⟩ := hNo i j hlt
  rcases hDisj with hEarly | ⟨hij, hlt2, hSharp⟩
  · exact hNotEarly.not_ge hEarly
  · exact (hNotSharp hij hSharp).not_gt hlt2

/-! ### 2. Product-Copy Replica Alternative & Local-Product Witness -/

/-- Specializes `Surgery.ProductCopy.alternative` via `k = 0` (`T * ‖critical j c‖ < 2`):
on `c ∈ exceptional ∧ ¬Ample c`, eventually at every `‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n`
scale, there exist `2 * (i + j) + 1 < n` with either `q * (j + 1) ≤ n + 1` or a sharp return
with `Replica c i j B ∧ Small c n i j A`. -/
public theorem product_copy_replica_or_early_of_not_ample
    {c : ℂ} {δ A H T B D : ℝ} {q : ℕ}
    (hexc : c ∈ exceptional) (hnotA : ¬Ample c)
    (hδ : 0 < δ) (hA : Span.scaleCost ≤ A) (hH : 2 ≤ H)
    (hT : 1 ≤ T) (hB : 1 ≤ B) (hD : 0 < D) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
      ∃ i j : ℕ, 2 * (i + j) + 1 < n ∧
        (q * (j + 1) ≤ n + 1 ∨
          (i < j ∧ T * ‖critical j c‖ < 2 ∧
            Surgery.ProductCopy.Replica c i j B ∧ Surgery.ProductCopy.Small c n i j A)) := by
  obtain ⟨_, _, hAlt⟩ :=
    Surgery.ProductCopy.alternative hδ hA hH hT hB hD q hq
  filter_upwards [hAlt hexc hnotA] with n hN hDyn hGain
  obtain ⟨i, j, hlt, _, hDisj⟩ := hN hDyn hGain
  refine ⟨i, j, hlt, ?_⟩
  rcases hDisj with hEarly | ⟨hij, hSharp, hRep, hSmall⟩
  · exact Or.inl hEarly
  · have h0 : T * ‖critical j c‖ < ‖critical 0 c‖ := hSharp 0 (Nat.zero_le i)
    have hc2 : ‖critical 0 c‖ ≤ 2 := critical_bound hexc.1 0
    exact Or.inr ⟨hij, lt_of_lt_of_le h0 hc2, hRep, hSmall⟩

/-- Planar zero-area criterion for `InfiniteReturns c` violating
`product_copy_replica_or_early_of_not_ample` infinitely often. -/
public theorem infiniteReturns_product_copy_no_replica_or_early_null
    {δ A H T B D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : Span.scaleCost ≤ A) (hH : 2 ≤ H)
    (hT : 1 ≤ T) (hB : 1 ≤ B) (hD : 0 < D) (hq : 0 < q) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n ∧
        ∀ i j : ℕ, 2 * (i + j) + 1 < n →
          n + 1 < q * (j + 1) ∧
            ¬(i < j ∧ T * ‖critical j c‖ < 2 ∧
              Surgery.ProductCopy.Replica c i j B ∧ Surgery.ProductCopy.Small c n i j A)} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hNo⟩, hEv⟩ :=
    (hc.2.and_eventually
      (product_copy_replica_or_early_of_not_ample
        hc.1.exceptional_mem hna hδ hA hH hT hB hD hq)).exists
  obtain ⟨i, j, hlt, hDisj⟩ := hEv hDyn hGain
  obtain ⟨hNotEarly, hNotRep⟩ := hNo i j hlt
  rcases hDisj with hEarly | hRep
  · exact hNotEarly.not_ge hEarly
  · exact hNotRep hRep

/-- Planar zero-area criterion from `Surgery.LocalProduct.obstruction`: the set of
`InfiniteReturns c` having infinitely many `‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n` scales
with no `LocalProduct.Witness c n i j A C` (for every `C ≥ 1`) has zero planar area. -/
public theorem infiniteReturns_local_product_no_witness_null
    {δ A B : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∀ C : ℝ, 1 ≤ C → ∃ᶠ n : ℕ in atTop,
        ‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
        ∀ i j : ℕ, ¬Surgery.LocalProduct.Witness c n i j A C} = 0 := by
  obtain ⟨C, hC, hObs⟩ := Surgery.LocalProduct.obstruction hδ hA
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hNoW⟩, hEv⟩ :=
    ((hc.2 C hC).and_eventually (hObs hc.1.exceptional_mem hna hB)).exists
  obtain ⟨i, j, hW⟩ := hEv hDyn hGain
  exact hNoW i j hW

/-! ### 3. Single-Deep Coverage & Pair Coverage Zero-Area Criteria -/

/-- Planar zero-area criterion from `Surgery.SingleDeep.coverage`. -/
public theorem infiniteReturns_single_deep_comparable_shield_null
    {δ A B K : ℝ} {q : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hA : 0 < A) (hB : 1 ≤ B) (hK : 1 ≤ K) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ i : ℕ in atTop, ∃ (H : ↑components) (m : ℕ), period H = i ∧ Low c A (i + m) ∧
        Surgery.OneBranch.Stage c H m δ ∧ Surgery.OneBranch.Comparable c H m δ K q ∧
        Surgery.FiniteSheet.Shield c H (m / 2) B} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.SingleDeep.coverage hc.1.exceptional_mem hδ0 hδ1 hA hB hK q hc.2⟩

/-- Planar zero-area criterion from `Surgery.SingleDeep.pair_coverage`. -/
public theorem infiniteReturns_single_deep_pair_sites_null
    {A δ : ℝ} {q : ℕ} (hA : 1 ≤ A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ p : ℕ in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
        Low c A (p + m) ∧ Surgery.OneBranch.Stage c H m δ ∧
        Surgery.SingleDeep.Pair c H m δ ∧
        ∀ i < m, ∀ g, MandelbrotArea.Schottky.Pull c ((1 + δ) * dist c (Periods.central H).val) i g →
          Surgery.FiniteSheet.Sites c ((1 + δ) * dist c (Periods.central H).val) p q g} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1,
    Surgery.SingleDeep.pair_coverage hc.1.exceptional_mem hA hδ0 hδ1 q hc.2⟩

/-! ### 4. Master Pass 39 Fusion -/

/-- Master Pass 39 obstruction bundle on `InfiniteReturns c ∧ ¬Ample c`: fuses
`optimal_product_sharp_return_or_early_of_not_ample` with `pass38_master_not_ample_bundle`
(Angular + Twice-gap + Two-Scale + Barrier + Whole-Product + Pass 36 cluster + Pass 31–32
`T`-free cubic). -/
public theorem pass39_master_not_ample_bundle
    {j q q_op N : ℕ} {A B_ts B_bar t δ_wp A_wp T_op δ_tw δ η ε : ℝ}
    (hA : 1 ≤ A) (hBts : 1 ≤ B_ts) (hBbar : 0 < B_bar) (ht : 0 < t)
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
  obtain ⟨B, hB, hP38⟩ :=
    pass38_master_not_ample_bundle (j := j) (q := q) (N := N)
      hA hBts hBbar ht hδwp hAwp hδtw0 hδtw1 hδ hη0 hη1 hε hN
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  obtain ⟨hAng, hEv38⟩ := hP38 hinf hnotA
  refine ⟨hAng, ?_⟩
  filter_upwards
    [optimal_product_sharp_return_or_early_of_not_ample
       hinf.exceptional_mem hnotA hδwp hTop hApos hqop,
     hEv38] with n hOP ⟨hTw, hTS, hBar, hWP, h36⟩
  exact ⟨hOP, hTw, hTS, hBar, hWP, h36⟩

end
end MandelbrotArea.Periods
