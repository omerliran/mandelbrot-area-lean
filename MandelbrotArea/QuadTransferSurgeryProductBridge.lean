module

public import MandelbrotArea.QuadTransferYoungerMasterBridge
public import MandelbrotArea.SurgeryProductPathGains
public import MandelbrotArea.SurgeryProductFlatReturn
public import MandelbrotArea.SurgeryProductLeapAlternative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surgery.ProductPath, ProductFlat, and ProductLeap Bridges (Pass 34)

This module bridges three prebuilt, previously unbridged `SurgeryProduct*` frontier
modules into the `QuadTransfer` obstruction and planar zero-area framework:

1. **Simultaneous Positive-Gain `SurgeryProduct` Triple Obstruction:**
   - `positive_gain_surgery_product_triple_obstruction_of_not_ample`: on
     `c ∈ exceptional ∧ ¬Ample c`, eventually every bounded-multiplier positive-gain return
     (`‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n`) simultaneously forces:
     - `ProductPath.obstruction` (`NearRecord` → `Failure` or `Plateau`),
     - `ProductFlat.alternative` (`ShortLift.Short` or a near-parabolic pair
       `B_f * ‖mulAt c (critical i c) (j - i) - 1‖ < 1`), and
     - `ProductLeap.alternative` (`ResidualProduct.Short` with either sublinear second index
       `q * (j + 1) ≤ n + 1` or `Replica ∧ Small ∧ Burst`).
2. **Complete Bounded-Return Dichotomy on `InfiniteReturns c ∧ ¬Ample c`:**
   - `bounded_return_quiet_cubic_or_product_dichotomy_of_not_ample`: at every sufficiently
     large bounded-multiplier return `‖dyn c (n + 1)‖ ≤ A`, EITHER `Contacts.gain c n < δ`
     (with Pass 31–32's `T`-free return & multiple-index cubic smallness whenever
     `Contacts.Deep c n B_d`) OR `δ ≤ Contacts.gain c n` (firing the full `ProductPath` +
     `ProductFlat` + `ProductLeap` triple).
3. **Three New Planar Zero-Area Criteria & Pass 34 Master Equivalence:**
   - `infiniteReturns_product_path_no_failure_or_plateau_null`
   - `infiniteReturns_product_flat_no_short_or_parabolic_pair_null`
   - `infiniteReturns_product_leap_no_short_or_burst_null`
   - `infiniteReturns_null_iff_master_pass34_obstruction`
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real BigOperators

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Surgery.ResidualProduct
open MandelbrotArea.Periods.Surgery.LocalProduct
open MandelbrotArea.Periods.Surgery.ProductPath
open MandelbrotArea.Periods.Surgery.OptimalProduct
open MandelbrotArea.Periods.Surgery.ProductCopy
open MandelbrotArea.Periods.Surgery.ProductLeap
open MandelbrotArea.Periods.Surgery.ProductFlat
open MandelbrotArea.Periods.Surgery.ShortLift
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.ReturnJet.Reciprocal.Translation
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Renorm.Visits.QuadTransfer.Bands.Test.Prefix
open Renorm.Visits.QuadTransfer.Bands.Test.Ratio

/-! ### 1. Simultaneous Positive-Gain `SurgeryProduct` Triple Obstruction -/

/-- On `c ∈ exceptional ∧ ¬Ample c`, eventually every bounded-multiplier positive-gain
return (`‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n`) simultaneously forces
`ProductPath.obstruction`, `ProductFlat.alternative`, and `ProductLeap.alternative`. -/
public theorem positive_gain_surgery_product_triple_obstruction_of_not_ample
    {δ A_p H A_f B_f T B_l D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hAp : H * Span.scaleCost ≤ A_p) (hH : 2 ≤ H)
    (hAf : 0 < A_f) (hBf : 1 ≤ B_f)
    (hT : 1 ≤ T) (hBl : 32 ≤ B_l) (hD : 0 < D) (hq : 0 < q) :
    ∃ C_p C_f C_l : ℝ, 1 ≤ C_p ∧ 1 ≤ C_f ∧ 1 ≤ C_l ∧
      ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
        ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
          (∀ m ≤ n, NearRecord c n m H C_p →
            ∀ L N : ℕ, N * (n - m) ≤ q * L →
              Failure c n n L A_p H C_p ∨ ∃ z, m ≤ z ∧ Plateau c n z L N A_p H C_p) ∧
          (ShortLift.Short c n q A_f C_f ∨
            ∃ i j, i < j ∧ j < n ∧ q * (j - i) ≤ n ∧
              ShortLift.Near c n i C_f ∧ ShortLift.Near c n j C_f ∧
              B_f * ‖mulAt c (critical i c) (j - i) - 1‖ < 1) ∧
          (∃ i j, 2 * (i + j) + 1 < n ∧ ResidualProduct.Short c n i j A_p H C_l ∧
            (q * (j + 1) ≤ n + 1 ∨
              (i < j ∧ (∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖) ∧
                Replica c i j B_l ∧ Small c n i j A_p ∧ Burst c n j q B_l))) := by
  have hAl : Span.scaleCost ≤ A_p :=
    (le_mul_of_one_le_left (zero_le_one.trans Span.scale_one) (by linarith)).trans hAp
  obtain ⟨C_p, hCp, hPath⟩ := ProductPath.obstruction hδ hAp hH q
  obtain ⟨C_f, hCf, hFlat⟩ := ProductFlat.alternative hδ hAf hBf hq
  obtain ⟨C_l, hCl, hLeap⟩ := ProductLeap.alternative hδ hAl hH hT hBl hD q hq
  refine ⟨C_p, C_f, C_l, hCp, hCf, hCl, fun {c} hexc hnotA ↦ ?_⟩
  filter_upwards [hPath hexc hnotA hD, hFlat hexc hnotA hD, hLeap hexc hnotA] with n hP hF hL
  intro hDyn hGain
  exact ⟨hP hDyn hGain, hF hDyn hGain, hL hDyn hGain⟩

/-! ### 2. Complete Bounded-Return Dichotomy (Quiet-Cubic vs Positive-Gain-Product) -/

/-- Complete dichotomy at every sufficiently large bounded-multiplier return
`‖dyn c (n + 1)‖ ≤ A` on `InfiniteReturns c ∧ ¬Ample c`:
- **Quiet-gain branch (`Contacts.gain c n < δ`):** whenever `Contacts.Deep c n B_d` holds,
  Pass 31–32's `T`-free return and multiple-index cubic signed-prefix `ε`-smallness hold.
- **Positive-gain branch (`δ ≤ Contacts.gain c n`):** the full `ProductPath` + `ProductFlat`
  + `ProductLeap` triple fires simultaneously. -/
public theorem bounded_return_quiet_cubic_or_product_dichotomy_of_not_ample
    {j q : ℕ} {A δ ε A_p H A_f B_f T B_l : ℝ}
    (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε)
    (hAp : H * Span.scaleCost ≤ A_p) (hH : 2 ≤ H)
    (hAf : 0 < A_f) (hBf : 1 ≤ B_f)
    (hT : 1 ≤ T) (hBl : 32 ≤ B_l) (hq : 0 < q) :
    ∃ B_d C_p C_f C_l : ℝ, 1 ≤ B_d ∧ 1 ≤ C_p ∧ 1 ≤ C_f ∧ 1 ≤ C_l ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
        ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ A →
          (Contacts.gain c n < δ ∧
            (Contacts.Deep c n B_d →
              ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
                  (proximity c n / (1 + δ)) ^ 2 ≤ ε ∧
              ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
                  ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε)) ∨
          (δ ≤ Contacts.gain c n ∧
            (∀ m ≤ n, NearRecord c n m H C_p →
              ∀ L N : ℕ, N * (n - m) ≤ q * L →
                Failure c n n L A_p H C_p ∨ ∃ z, m ≤ z ∧ Plateau c n z L N A_p H C_p) ∧
            (ShortLift.Short c n q A_f C_f ∨
              ∃ i j', i < j' ∧ j' < n ∧ q * (j' - i) ≤ n ∧
                ShortLift.Near c n i C_f ∧ ShortLift.Near c n j' C_f ∧
                B_f * ‖mulAt c (critical i c) (j' - i) - 1‖ < 1) ∧
            (∃ i j', 2 * (i + j') + 1 < n ∧ ResidualProduct.Short c n i j' A_p H C_l ∧
              (q * (j' + 1) ≤ n + 1 ∨
                (i < j' ∧ (∀ k ≤ i, T * ‖critical j' c‖ < ‖critical k c‖) ∧
                  Replica c i j' B_l ∧ Small c n i j' A_p ∧ Burst c n j' q B_l)))) := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  obtain ⟨B_d, hBd, hYC⟩ :=
    younger_and_deep_multiple_index_cubic_obstruction_of_not_ample (j := j) hA hδ hε
  obtain ⟨C_p, C_f, C_l, hCp, hCf, hCl, hTrip⟩ :=
    positive_gain_surgery_product_triple_obstruction_of_not_ample
      hδ hAp hH hAf hBf hT hBl hApos hq
  refine ⟨B_d, C_p, C_f, C_l, hBd, hCp, hCf, hCl, fun {c} hinf hnotA ↦ ?_⟩
  filter_upwards [(hYC hinf hnotA).2, hTrip hinf.exceptional_mem hnotA] with n hCub hTr
  intro hDyn
  by_cases hg : δ ≤ Contacts.gain c n
  · exact Or.inr ⟨hg, hTr hDyn hg⟩
  · exact Or.inl ⟨lt_of_not_ge hg, fun hDeep ↦ hCub hDeep hDyn⟩

/-! ### 3. Three New Planar Zero-Area Criteria & Pass 34 Master Equivalence -/

/-- Planar zero-area criterion from `Surgery.ProductPath.obstruction`. -/
public theorem infiniteReturns_product_path_no_failure_or_plateau_null
    {δ A H D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : H * Span.scaleCost ≤ A) (hH : 2 ≤ H) (hD : 0 < D) :
    ∃ C : ℝ, 1 ≤ C ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n ∧
          ∃ m ≤ n, NearRecord c n m H C ∧
            ∃ L N : ℕ, N * (n - m) ≤ q * L ∧
              ¬Failure c n n L A H C ∧ ∀ z, m ≤ z → ¬Plateau c n z L N A H C} = 0 := by
  obtain ⟨C, hC, hObs⟩ := ProductPath.obstruction hδ hA hH q
  refine ⟨C, hC, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, m, hmn, hNear, L, N, hLN, hnf, hnp⟩, hEv⟩ :=
    (hc.2.and_eventually (hObs hc.1.exceptional_mem hna hD)).exists
  rcases hEv hDyn hGain m hmn hNear L N hLN with hf | ⟨z, hmz, hp⟩
  · exact hnf hf
  · exact hnp z hmz hp

/-- Planar zero-area criterion from `Surgery.ProductFlat.alternative`. -/
public theorem infiniteReturns_product_flat_no_short_or_parabolic_pair_null
    {δ A B D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : 0 < A) (hB : 1 ≤ B) (hD : 0 < D) (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n ∧
          ¬ShortLift.Short c n q A C ∧
          ∀ i j, i < j → j < n → q * (j - i) ≤ n →
            ShortLift.Near c n i C → ShortLift.Near c n j C →
            1 ≤ B * ‖mulAt c (critical i c) (j - i) - 1‖} = 0 := by
  obtain ⟨C, hC, hAlt⟩ := ProductFlat.alternative hδ hA hB hq
  refine ⟨C, hC, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hns, hnp⟩, hEv⟩ :=
    (hc.2.and_eventually (hAlt hc.1.exceptional_mem hna hD)).exists
  rcases hEv hDyn hGain with hs | ⟨i, j, hij, hjn, hqji, hni, hnj, hlt⟩
  · exact hns hs
  · exact hlt.not_ge (hnp i j hij hjn hqji hni hnj)

/-- Planar zero-area criterion from `Surgery.ProductLeap.alternative`. -/
public theorem infiniteReturns_product_leap_no_short_or_burst_null
    {δ A H T B D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : Span.scaleCost ≤ A) (hH : 2 ≤ H)
    (hT : 1 ≤ T) (hB : 32 ≤ B) (hD : 0 < D) (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n ∧
          ∀ i j, 2 * (i + j) + 1 < n → ResidualProduct.Short c n i j A H C →
            n + 1 < q * (j + 1) ∧
            ¬(i < j ∧ (∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖) ∧
              Replica c i j B ∧ Small c n i j A ∧ Burst c n j q B)} = 0 := by
  obtain ⟨C, hC, hAlt⟩ := ProductLeap.alternative hδ hA hH hT hB hD q hq
  refine ⟨C, hC, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hall⟩, hEv⟩ :=
    (hc.2.and_eventually (hAlt hc.1.exceptional_mem hna)).exists
  obtain ⟨i, j, hij, hSh, hdisj⟩ := hEv hDyn hGain
  obtain ⟨hgt, hnb⟩ := hall i j hij hSh
  rcases hdisj with hle | hburst
  · exact hgt.not_ge hle
  · exact hnb hburst

/-- Exact Pass 34 master equivalence upgrading Pass 33 with all three `SurgeryProduct`
positive-gain obstructions (`ProductPath`, `ProductFlat`, `ProductLeap`). -/
public theorem infiniteReturns_null_iff_master_pass34_obstruction :
    volume {c : ℂ | InfiniteReturns c} = 0 ↔
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ residual ∧ ¬Ample c ∧ ¬Nonrecurrent c ∧
        (∀ A δ : ℝ, 1 ≤ A → 0 < δ →
          ∀ᶠ p : ℕ in atTop, ∀ (H : ↑components) (m : ℕ),
            period H = p → Cluster.Nearest c p H → m < p →
            Low c A m → Low c A (p + m) → ¬Surgery.Younger.Only c H δ m) ∧
        (∀ A δ ε : ℝ, 1 ≤ A → 0 < δ → 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
          ∀ n : ℕ, 0 < n → Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
            ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2 ≤ ε) ∧
        (∀ (j : ℕ) (A δ ε : ℝ), 1 ≤ A → 0 < δ → 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
          ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
            ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
              ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε) ∧
        (∀ (δ A_p H A_f B_f T B_l D : ℝ) (q : ℕ),
          0 < δ → H * Span.scaleCost ≤ A_p → 2 ≤ H →
          0 < A_f → 1 ≤ B_f → 1 ≤ T → 32 ≤ B_l → 0 < D → 0 < q →
          ∃ C_p C_f C_l : ℝ, 1 ≤ C_p ∧ 1 ≤ C_f ∧ 1 ≤ C_l ∧
            ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
              (∀ m ≤ n, NearRecord c n m H C_p →
                ∀ L N : ℕ, N * (n - m) ≤ q * L →
                  Failure c n n L A_p H C_p ∨ ∃ z, m ≤ z ∧ Plateau c n z L N A_p H C_p) ∧
              (ShortLift.Short c n q A_f C_f ∨
                ∃ i j, i < j ∧ j < n ∧ q * (j - i) ≤ n ∧
                  ShortLift.Near c n i C_f ∧ ShortLift.Near c n j C_f ∧
                  B_f * ‖mulAt c (critical i c) (j - i) - 1‖ < 1) ∧
              (∃ i j, 2 * (i + j) + 1 < n ∧ ResidualProduct.Short c n i j A_p H C_l ∧
                (q * (j + 1) ≤ n + 1 ∨
                  (i < j ∧ (∀ k ≤ i, T * ‖critical j c‖ < ‖critical k c‖) ∧
                    Replica c i j B_l ∧ Small c n i j A_p ∧ Burst c n j q B_l))))} = 0 := by
  constructor
  · intro h0
    exact measure_mono_null (fun c hc ↦ hc.1) h0
  · intro hnull
    rw [infiniteReturns_null_iff_master_pass33_obstruction]
    refine measure_mono_null (fun c hc ↦ ?_) hnull
    rcases hc with ⟨hinf, hres, hamp, hnr, hY, _, hCub, hIdx, _, _⟩
    refine ⟨hinf, hres, hamp, hnr, hY, hCub, hIdx, ?_⟩
    intro δ A_p H A_f B_f T B_l D q hδ hAp hH hAf hBf hT hBl hD hq
    obtain ⟨C_p, C_f, C_l, hCp, hCf, hCl, hTrip⟩ :=
      positive_gain_surgery_product_triple_obstruction_of_not_ample
        hδ hAp hH hAf hBf hT hBl hD hq
    exact ⟨C_p, C_f, C_l, hCp, hCf, hCl, hTrip hinf.exceptional_mem hamp⟩

end
end MandelbrotArea.Periods
