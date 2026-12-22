module

public import MandelbrotArea.QuadTransferMultipleIndexCubicBridge
public import MandelbrotArea.SurgeryYoungerCoverage
public import MandelbrotArea.Residual
public import MandelbrotArea.SignedPrefixNull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surgery.Younger Coverage, Residual Locus, and Pass 33 Master Obstruction Bridge

This module bridges the prebuilt `SurgeryYoungerCoverage` (`Surgery.Younger.obstruction` &
`Surgery.Younger.coverage`), `Residual` (`exceptional_ae_residual`), and `SignedPrefixNull`
into the Pass 29–32 `T`-free Cauchy–Harnack / cubic signed-prefix / `GoodScale`-chain
framework:

1. **`Surgery.Younger` Zero-Area Criterion & `Residual` Typicality:**
   - `infiniteReturns_younger_only_null`: planar measure zero for `InfiniteReturns` parameters
     admitting infinitely many nearest young components `H` (`period H = p`, `Cluster.Nearest c p H`)
     with `m < p`, `Low c A m`, `Low c A (p + m)`, and `Surgery.Younger.Only c H δ m`.
   - `infiniteReturns_ae_residual`: Lebesgue-a.e. `InfiniteReturns c` lies in `residual`.
2. **Simultaneous Obstruction Bundles on `InfiniteReturns c ∧ ¬Ample c`:**
   - `younger_and_deep_multiple_index_cubic_obstruction_of_not_ample`
   - `deep_return_triple_gap_signed_and_cubic_obstruction_of_not_ample`
   - `infiniteReturns_deep_model_and_younger_master_bundle_of_not_ample`
3. **Pass 33 Master Equivalence:**
   - `infiniteReturns_null_iff_master_pass33_obstruction`: exact equivalence reducing
     `volume {c : ℂ | InfiniteReturns c} = 0` to the `residual` locus simultaneously carrying
     `¬Ample c`, `¬Nonrecurrent c`, `Surgery.Younger.obstruction`, `SignedPrefixNull` +
     `DeepReturnNull` gap obstructions, and all Pass 29–32 `T`-free Cauchy–Harnack,
     `GoodScale`-chain, `Ramified.reach`, and multiple-index cubic obstructions.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real BigOperators

namespace MandelbrotArea.Periods

noncomputable section

open MandelbrotArea.Schottky
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.ReturnJet.Reciprocal.Translation
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers
open Renorm.Visits.Rescaling.Span.Branch
open Renorm.Visits.QuadTransfer.Cutoff
open Renorm.Visits.QuadTransfer.Bands
open Renorm.Visits.QuadTransfer.Bands.Test.Prefix
open Renorm.Visits.QuadTransfer.Bands.Test.Ratio

/-! ### 1. `Surgery.Younger` Zero-Area Criterion & `Residual` Typicality -/

/-- Planar zero-area criterion from `Surgery.Younger.coverage`: `InfiniteReturns` parameters
admitting infinitely many nearest young components `H` (`period H = p`, `Cluster.Nearest c p H`)
with `m < p`, `Low c A m`, `Low c A (p + m)`, and `Surgery.Younger.Only c H δ m` have
planar Lebesgue measure zero. -/
public theorem infiniteReturns_younger_only_null
    {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    volume {c : ℂ | InfiniteReturns c ∧
      ∃ᶠ p : ℕ in atTop, ∃ (H : ↑components) (m : ℕ),
        period H = p ∧ Cluster.Nearest c p H ∧ m < p ∧
        Low c A m ∧ Low c A (p + m) ∧ Surgery.Younger.Only c H δ m} = 0 := by
  refine measure_mono_null (fun c hc ↦ ?_) ample_null
  exact ⟨hc.1.exceptional_mem.1, Surgery.Younger.coverage hc.1.exceptional_mem hA hδ hc.2⟩

/-- Lebesgue-almost every `InfiniteReturns` parameter lies in `Residual.residual` (so it is
repelling, has an injective critical orbit, is a Lebesgue density point of `exceptional`,
has subexponential parameter-derivative growth, and satisfies
`Expanding c → HasSum (fun n ↦ (dyn c n)⁻¹) 0`). -/
public theorem infiniteReturns_ae_residual :
    ∀ᵐ c : ℂ ∂volume, InfiniteReturns c → c ∈ residual := by
  filter_upwards [eventuallyEqSet_iff.mp exceptional_ae_residual] with c hc hinf
  exact hc.mp hinf.exceptional_mem

/-! ### 2. Simultaneous Obstruction Bundles on `InfiniteReturns c ∧ ¬Ample c` -/

/-- On `InfiniteReturns c ∧ ¬Ample c`, simultaneously bundles `Surgery.Younger.obstruction`
with Pass 31's `T`-free return cubic smallness and Pass 32's `T`-free multiple-index
cubic smallness. -/
public theorem younger_and_deep_multiple_index_cubic_obstruction_of_not_ample
    {j : ℕ} {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      (∀ᶠ p : ℕ in atTop, ∀ (H : ↑components) (m : ℕ),
        period H = p → Cluster.Nearest c p H → m < p →
        Low c A m → Low c A (p + m) → ¬Surgery.Younger.Only c H δ m) ∧
      (∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
            (proximity c n / (1 + δ)) ^ 2 ≤ ε ∧
        ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
            ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε) := by
  obtain ⟨B₁, hB₁, hRet⟩ := deep_return_signed_prefix_cubic_uniform_small hA hδ hε
  obtain ⟨B₂, hB₂, hIdx⟩ :=
    deep_index_signed_prefix_cubic_uniform_small_of_not_ample (j := j) hA hδ hε
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun {c} hinf hnotA ↦ ?_⟩
  refine ⟨Surgery.Younger.obstruction hinf.exceptional_mem hnotA hA hδ, ?_⟩
  filter_upwards [hIdx hinf hnotA, eventually_ge_atTop 1] with n hI hn1
  intro hDeep hDyn
  have hD1 : Contacts.Deep c n B₁ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeep i hi)
  have hD2 : Contacts.Deep c n B₂ := fun i hi ↦
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans (hDeep i hi)
  exact ⟨hRet hinf (by omega) hD1 hDyn, hI hD2 hDyn⟩

/-- Simultaneous triple obstruction at every sufficiently deep
`Contacts.Deep c n B ∧ ‖dyn c (n + 1)‖ ≤ A` scale on `InfiniteReturns c ∧ ¬Ample c`:
1. `SignedPrefixNull` signed-prefix gap bound,
2. `DeepReturnNull` parameter-derivative gap bound,
3. Pass 31's `T`-free cubic signed-prefix proximity bound. -/
public theorem deep_return_triple_gap_signed_and_cubic_obstruction_of_not_ample
    {A δ ε : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
        (∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
          R * ‖signedSum c n‖ ^ 2 ≤
            640 * ‖critical n c‖ * ReturnJet.Reciprocal.Translation.cost c ‖signedSum c n‖ (n + 1)) ∧
        (∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
          R * ‖deriv (critical n) c‖ ^ 2 ≤
            4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8) ∧
        ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
            (proximity c n / (1 + δ)) ^ 2 ≤ ε := by
  obtain ⟨B, hB, hCoup⟩ :=
    deep_return_coupled_gap_and_tfree_cubic_prefix_obstruction_of_not_ample hA hδ hε
  refine ⟨B, hB, fun {c} hinf hnotA ↦ ?_⟩
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hSigned := nonAmple_prefix_gap_obstruction hinf hnotA hApos
  filter_upwards [hSigned, hCoup hinf hnotA] with n hS hC
  intro hDeep hDyn
  exact ⟨hS hDyn, (hC hDeep hDyn).1, (hC hDeep hDyn).2⟩

/-- Master post-Pass-28 obstruction bundle on `InfiniteReturns c ∧ ¬Ample c`:
simultaneously packages `Surgery.Younger.obstruction`, Pass 29's `model` Cauchy–Harnack
bound, Pass 30's `GoodScale`-chain proximity upper bound, Pass 31's `T`-free return cubic
+ `Ramified.reach` smallness, and Pass 32's `T`-free multiple-index cubic smallness. -/
public theorem infiniteReturns_deep_model_and_younger_master_bundle_of_not_ample
    {j : ℕ} {K ε_c A δ ε : ℝ}
    (hK : 1 ≤ K) (hεc : 0 < ε_c) (hA : 1 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ B T_m L C : ℝ, 1 ≤ B ∧ 1 ≤ T_m ∧ 6000 ≤ L ∧ 1 ≤ C ∧
      ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
        (∀ᶠ p : ℕ in atTop, ∀ (H : ↑components) (m : ℕ),
          period H = p → Cluster.Nearest c p H → m < p →
          Low c A m → Low c A (p + m) → ¬Surgery.Younger.Only c H δ m) ∧
        (∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
          (‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T_m * ‖model n c‖ ∧
          ‖∑ i ∈ Finset.range (n + 1), (dyn c i)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2 ≤ ε ∧
          ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
              ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε ∧
          (∀ {m : ℕ} (i : Fin (m + 1) → ℕ),
            0 < m → StrictMono i → i 0 = 0 → i (Fin.last m) = n →
            (∀ r : Fin m, GoodScale c K L C (i r.succ)) →
            ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε_c * stretch c n 0)) ^ m *
                (proximity c n / (1 + δ))) ^ 2 ≤
              88 * T_m * ‖model n c‖)) := by
  obtain ⟨B₁, T_m, L, C, hB₁, hTm, hL, hC, hGS⟩ :=
    deep_goodScale_chain_proximity_upper_bound_of_not_ample hK hεc hA hδ
  obtain ⟨B₂, T_m', hB₂, hTm', hMod⟩ := deep_model_deriv_sq_bound_of_not_ample hA hδ
  obtain ⟨B₃, hB₃, hYC⟩ :=
    younger_and_deep_multiple_index_cubic_obstruction_of_not_ample (j := j) hA hδ hε
  let B := max B₁ (max B₂ B₃)
  let Tm := max T_m T_m'
  refine ⟨B, Tm, L, C, hB₁.trans (le_max_left _ _), hTm.trans (le_max_left _ _), hL, hC,
    fun {c} hinf hnotA ↦ ?_⟩
  obtain ⟨hY, hCub⟩ := hYC hinf hnotA
  refine ⟨hY, ?_⟩
  filter_upwards [hMod hinf.exceptional_mem.2 hnotA, hGS hinf hnotA, hCub] with n hM hG hC_n
  intro hDeep hDyn
  have hD1 : Contacts.Deep c n B₁ := fun r hr ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans (hDeep r hr)
  have hD2 : Contacts.Deep c n B₂ := fun r hr ↦
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)).trans
      (hDeep r hr)
  have hD3 : Contacts.Deep c n B₃ := fun r hr ↦
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)).trans
      (hDeep r hr)
  have hM' : (‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * Tm * ‖model n c‖ :=
    (hM hD2 hDyn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        (norm_nonneg _))
  refine ⟨hM', (hC_n hD3 hDyn).1, (hC_n hD3 hDyn).2, fun i hm hmono hi0 hlast hgood ↦ ?_⟩
  exact (hG hD1 hDyn i hm hmono hi0 hlast hgood).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      (norm_nonneg _))

/-! ### 3. Pass 33 Master Equivalence -/

/-- Exact Pass 33 reduction of `volume {c : ℂ | InfiniteReturns c} = 0` to the `residual`
non-ample, recurrent locus simultaneously carrying `Surgery.Younger.obstruction`,
`SignedPrefixNull` + `DeepReturnNull` gap obstructions, and all Pass 29–32 `T`-free
Cauchy–Harnack, `GoodScale`-chain, `Ramified.reach`, and multiple-index cubic obstructions. -/
public theorem infiniteReturns_null_iff_master_pass33_obstruction :
    volume {c : ℂ | InfiniteReturns c} = 0 ↔
      volume {c : ℂ | InfiniteReturns c ∧ c ∈ residual ∧ ¬Ample c ∧ ¬Nonrecurrent c ∧
        (∀ A δ : ℝ, 1 ≤ A → 0 < δ →
          ∀ᶠ p : ℕ in atTop, ∀ (H : ↑components) (m : ℕ),
            period H = p → Cluster.Nearest c p H → m < p →
            Low c A m → Low c A (p + m) → ¬Surgery.Younger.Only c H δ m) ∧
        (∀ A δ : ℝ, 1 ≤ A → 0 < δ → ∃ B T_m : ℝ, 1 ≤ B ∧ 1 ≤ T_m ∧
          ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
            (‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T_m * ‖model n c‖) ∧
        (∀ A δ ε : ℝ, 1 ≤ A → 0 < δ → 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
          ∀ n : ℕ, 0 < n → Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
            ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2 ≤ ε) ∧
        (∀ (j : ℕ) (A δ ε : ℝ), 1 ≤ A → 0 < δ → 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
          ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
            ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
              ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε) ∧
        (∀ K ε_c A δ : ℝ, 1 ≤ K → 0 < ε_c → 1 ≤ A → 0 < δ →
          ∃ B T_m L C : ℝ, 1 ≤ B ∧ 1 ≤ T_m ∧ 6000 ≤ L ∧ 1 ≤ C ∧
            ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
              ∀ {m : ℕ} (i : Fin (m + 1) → ℕ),
                0 < m → StrictMono i → i 0 = 0 → i (Fin.last m) = n →
                (∀ r : Fin m, GoodScale c K L C (i r.succ)) →
                ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε_c * stretch c n 0)) ^ m *
                    (proximity c n / (1 + δ))) ^ 2 ≤
                  88 * T_m * ‖model n c‖) ∧
        (∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
          (∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
            R * ‖signedSum c n‖ ^ 2 ≤
              640 * ‖critical n c‖ * ReturnJet.Reciprocal.Translation.cost c ‖signedSum c n‖ (n + 1)) ∧
          (∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
            R * ‖deriv (critical n) c‖ ^ 2 ≤
              4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8))} = 0 := by
  constructor
  · intro h0
    exact measure_mono_null (fun c hc ↦ hc.1) h0
  · intro hnull
    set S : Set ℂ :=
      {c : ℂ | InfiniteReturns c ∧ c ∈ residual ∧ ¬Ample c ∧ ¬Nonrecurrent c ∧
        (∀ A δ : ℝ, 1 ≤ A → 0 < δ →
          ∀ᶠ p : ℕ in atTop, ∀ (H : ↑components) (m : ℕ),
            period H = p → Cluster.Nearest c p H → m < p →
            Low c A m → Low c A (p + m) → ¬Surgery.Younger.Only c H δ m) ∧
        (∀ A δ : ℝ, 1 ≤ A → 0 < δ → ∃ B T_m : ℝ, 1 ≤ B ∧ 1 ≤ T_m ∧
          ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
            (‖deriv (model n) c‖ * (proximity c n / (1 + δ))) ^ 2 ≤ 88 * T_m * ‖model n c‖) ∧
        (∀ A δ ε : ℝ, 1 ≤ A → 0 < δ → 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
          ∀ n : ℕ, 0 < n → Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
            ‖∑ j ∈ Finset.range (n + 1), (dyn c j)⁻¹‖ ^ 2 * ‖dyn c n‖ ^ 3 *
              (proximity c n / (1 + δ)) ^ 2 ≤ ε) ∧
        (∀ (j : ℕ) (A δ ε : ℝ), 1 ≤ A → 0 < δ → 0 < ε → ∃ B : ℝ, 1 ≤ B ∧
          ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
            ‖∑ i ∈ Finset.range (Powers.index n j + 1), (dyn c i)⁻¹‖ ^ 2 *
              ‖dyn c (Powers.index n j)‖ ^ 3 * (proximity c n / (1 + δ)) ^ 2 ≤ ε) ∧
        (∀ K ε_c A δ : ℝ, 1 ≤ K → 0 < ε_c → 1 ≤ A → 0 < δ →
          ∃ B T_m L C : ℝ, 1 ≤ B ∧ 1 ≤ T_m ∧ 6000 ≤ L ∧ 1 ≤ C ∧
            ∀ᶠ n : ℕ in atTop, Contacts.Deep c n B → ‖dyn c (n + 1)‖ ≤ A →
              ∀ {m : ℕ} (i : Fin (m + 1) → ℕ),
                0 < m → StrictMono i → i 0 = 0 → i (Fin.last m) = n →
                (∀ r : Fin m, GoodScale c K L C (i r.succ)) →
                ((1 / (K * ‖c‖)) * ((m : ℝ) / (ε_c * stretch c n 0)) ^ m *
                    (proximity c n / (1 + δ))) ^ 2 ≤
                  88 * T_m * ‖model n c‖) ∧
        (∀ L : ℝ, 0 < L → ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ L →
          (∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
            R * ‖signedSum c n‖ ^ 2 ≤
              640 * ‖critical n c‖ * ReturnJet.Reciprocal.Translation.cost c ‖signedSum c n‖ (n + 1)) ∧
          (∀ R : ℝ, 0 < R → (∀ i < n, R ≤ dist (critical i c) (critical n c)) →
            R * ‖deriv (critical n) c‖ ^ 2 ≤
              4096 * ‖critical n c‖ * ‖dyn c n‖ ^ 2 * ((n : ℝ) + 1) ^ 8))}
    have hdiff :
        {c : ℂ | InfiniteReturns c} \ S ⊆
          {c : ℂ | InfiniteReturns c ∧ c ∉ residual} ∪
            {c : ℂ | c ∈ M ∧ Ample c} ∪
            {c : ℂ | Nonrecurrent c} := by
      intro c ⟨hinf, hnot⟩
      by_cases hres : c ∈ residual
      · by_cases hamp : Ample c
        · exact Or.inl (Or.inr ⟨hinf.exceptional_mem.1, hamp⟩)
        · by_cases hnr : Nonrecurrent c
          · exact Or.inr hnr
          · exfalso
            apply hnot
            refine ⟨hinf, hres, hamp, hnr, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro A δ hA hδ
              exact Surgery.Younger.obstruction hinf.exceptional_mem hamp hA hδ
            · intro A δ hA hδ
              obtain ⟨B, T_m, hB, hTm, hM⟩ := deep_model_deriv_sq_bound_of_not_ample hA hδ
              exact ⟨B, T_m, hB, hTm, hM hinf.exceptional_mem.2 hamp⟩
            · intro A δ ε hA hδ hε
              obtain ⟨B, hB, hCub⟩ := deep_return_signed_prefix_cubic_uniform_small hA hδ hε
              exact ⟨B, hB, fun n hn hDeep hDyn ↦ hCub hinf hn hDeep hDyn⟩
            · intro j A δ ε hA hδ hε
              obtain ⟨B, hB, hIdx⟩ :=
                deep_index_signed_prefix_cubic_uniform_small_of_not_ample (j := j) hA hδ hε
              exact ⟨B, hB, hIdx hinf hamp⟩
            · intro K ε_c A δ hK hεc hA hδ
              obtain ⟨B, T_m, L, C, hB, hTm, hL, hC, hGS⟩ :=
                deep_goodScale_chain_proximity_upper_bound_of_not_ample hK hεc hA hδ
              exact ⟨B, T_m, L, C, hB, hTm, hL, hC, hGS hinf hamp⟩
            · intro L hL
              have hS := nonAmple_prefix_gap_obstruction hinf hamp hL
              have hG := not_frequently.mp fun h ↦
                hamp (ample_of_frequently_deep_deriv_gap hinf hL h)
              filter_upwards [hS, hG] with n hSn hGn hDyn
              exact ⟨hSn hDyn, fun R hR hgap ↦ le_of_not_gt fun hlt ↦ hGn ⟨hDyn, R, hR, hgap, hlt⟩⟩
      · exact Or.inl (Or.inl ⟨hinf, hres⟩)
    have hres_null : volume {c : ℂ | InfiniteReturns c ∧ c ∉ residual} = 0 := by
      have hae : ∀ᵐ c : ℂ ∂volume, ¬(InfiniteReturns c ∧ c ∉ residual) := by
        filter_upwards [infiniteReturns_ae_residual] with c hc h
        exact h.2 (hc h.1)
      simpa [ae_iff] using hae
    have hunion_null :
        volume ({c : ℂ | InfiniteReturns c ∧ c ∉ residual} ∪
          {c : ℂ | c ∈ M ∧ Ample c} ∪
          {c : ℂ | Nonrecurrent c}) = 0 :=
      measure_union_null (measure_union_null hres_null ample_null) nonrecurrent_null
    refine measure_mono_null (fun c hc ↦ ?_) (measure_union_null hnull hunion_null)
    by_cases hm : c ∈ S
    · exact Or.inl hm
    · exact Or.inr (hdiff ⟨hc, hm⟩)

end
end MandelbrotArea.Periods
