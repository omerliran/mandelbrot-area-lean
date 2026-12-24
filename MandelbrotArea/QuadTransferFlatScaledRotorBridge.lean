module

public import MandelbrotArea.QuadTransferSurgeryProductBridge
public import MandelbrotArea.SurgeryProductFlatScaled
public import MandelbrotArea.SurgeryWideFlatScaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit ProductFlat.scaled, WideFlat.scaled Rotor, and Pass 35 Master Bridge

This module bridges two more prebuilt, previously unbridged frontier modules
(`SurgeryProductFlatScaled` and `SurgeryWideFlatScaled`) into the `QuadTransfer`
framework, and eliminates the existential `∃ z ∈ zeros c n` witness in both via
`0 ∈ zeros c n` and `‖c‖ ≤ 2` on `M`:

1. **Explicit `zeros`-Free Thresholds:**
   - `zero_mem_zeros`: `0 ∈ zeros c n`.
   - `product_flat_scaled_explicit_of_not_ample`: on `c ∈ exceptional ∧ ¬Ample c`,
     eventually at every positive-gain return `‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n`,
     either `ShortLift.Short c n q A C` or there exists `k > 0` with `q * k ≤ n` such that
     every `r ≥ 32 * B * C * ‖dyn c n‖` separated from early iterates satisfies
     `LocalCubic.Target.Flat c (critical n c) k r B`.
   - `wide_flat_scaled_explicit_of_not_ample`: on `c ∈ exceptional ∧ ¬Ample c`,
     eventually at every positive-gain return, either `ShortLift.Short c n q A C` or
     every `R ≥ 2000000000 * C * ‖dyn c n‖` satisfies
     `Gap.Rotor.LocalCubic.Target.Start c (critical n c) (n / q + 1) R → Gap.Rotor.Return c (critical n c) (n / q + 1) R ε`.
2. **Residual Positive-Gain Bundle & New Planar Zero-Area Criteria:**
   - `residual_positive_gain_flat_and_rotor_bundle_of_not_ample`
   - `infiniteReturns_product_flat_scaled_violation_null`
   - `infiniteReturns_wide_flat_rotor_violation_null`
   - `infiniteReturns_null_iff_master_pass35_obstruction`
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
open MandelbrotArea.Periods.Surgery.ProductCopy
open MandelbrotArea.Periods.Surgery.ProductLeap
open MandelbrotArea.Periods.Surgery.ProductFlat
open MandelbrotArea.Periods.Surgery.ShortLift
open MandelbrotArea.Periods.Surgery.WideFlat
open MandelbrotArea.Periods.Renorm.Recurrence
open MandelbrotArea.Periods.ReturnJet.Reciprocal.Translation
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap.RigidReturn
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Gap.Rotor
open Renorm Renorm.Envelope Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open Renorm.Visits.Rescaling
open Renorm.Visits.Rescaling.Span
open Renorm.Visits.Rescaling.Span.Powers

/-! ### 1. Explicit `zeros`-Free `ProductFlat.scaled` & `WideFlat.scaled` Obstructions -/

/-- `0` is always a depth-`0` precritical point in `zeros c n`. -/
public lemma zero_mem_zeros (c : ℂ) (n : ℕ) : (0 : ℂ) ∈ zeros c n :=
  ⟨0, Nat.zero_le n, rfl⟩

/-- Explicit `zeros`-free form of `ProductFlat.scaled` on `c ∈ exceptional ∧ ¬Ample c`,
eliminating `∃ z ∈ zeros c n` via `0 ∈ zeros c n` and `‖c‖ ≤ 2`. -/
public theorem product_flat_scaled_explicit_of_not_ample
    {δ A B D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : 0 < A) (hB : 1 ≤ B) (hD : 0 < D) (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ShortLift.Short c n q A C ∨
          ∃ k : ℕ, 0 < k ∧ q * k ≤ n ∧ ∀ r : ℝ,
            32 * B * C * ‖dyn c n‖ ≤ r →
            (∀ i, q * (i + 1) ≤ n → 16384 * B * r ≤ dist (critical i c) (critical n c)) →
            LocalCubic.Target.Flat c (critical n c) k r B := by
  obtain ⟨C, hC, hSc⟩ := ProductFlat.scaled hδ hA hB hq
  refine ⟨C, hC, fun {c} hexc hnotA ↦ ?_⟩
  have hc2 : ‖c‖ ≤ 2 := critical_bound hexc.1 0
  filter_upwards [hSc hexc hnotA hD] with n hN
  intro hDyn hGain
  rcases hN hDyn hGain with hSh | ⟨k, hk, hqk, hFlat⟩
  · exact Or.inl hSh
  · refine Or.inr ⟨k, hk, hqk, fun r hr hsep ↦ hFlat r ⟨0, zero_mem_zeros c n, ?_⟩ hsep⟩
    have hdist0 : dist (0 : ℂ) c = ‖c‖ := by simp [dist_zero_left]
    rw [hdist0]
    have h1 : 16 * B * (C * (‖c‖ * ‖dyn c n‖)) ≤ 32 * B * C * ‖dyn c n‖ := by
      have hfac : 0 ≤ 16 * B * C * ‖dyn c n‖ := by positivity
      have hm := mul_le_mul_of_nonneg_left hc2 hfac
      linarith
    exact h1.trans hr

/-- Explicit `zeros`-free form of `WideFlat.scaled` on `c ∈ exceptional ∧ ¬Ample c`,
eliminating `∃ z ∈ zeros c n` via `0 ∈ zeros c n` and `‖c‖ ≤ 2`. -/
public theorem wide_flat_scaled_explicit_of_not_ample
    {δ A ε D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : 0 < A) (hε : 0 < ε) (hD : 0 < D) (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
        ShortLift.Short c n q A C ∨
          ∀ R : ℝ, 2000000000 * C * ‖dyn c n‖ ≤ R →
            LocalCubic.Target.Start c (critical n c) (n / q + 1) R →
            Return c (critical n c) (n / q + 1) R ε := by
  obtain ⟨C, hC, hSc⟩ := WideFlat.scaled hδ hA hε hq
  refine ⟨C, hC, fun {c} hexc hnotA ↦ ?_⟩
  have hc2 : ‖c‖ ≤ 2 := critical_bound hexc.1 0
  filter_upwards [hSc hexc hnotA hD] with n hN
  intro hDyn hGain
  rcases hN hDyn hGain with hSh | hRot
  · exact Or.inl hSh
  · refine Or.inr fun R hR hSt ↦ hRot R ⟨0, zero_mem_zeros c n, ?_⟩ hSt
    have hdist0 : dist (0 : ℂ) c = ‖c‖ := by simp [dist_zero_left]
    rw [hdist0]
    have h1 : 1000000000 * (C * (‖c‖ * ‖dyn c n‖)) ≤ 2000000000 * C * ‖dyn c n‖ := by
      have hfac : 0 ≤ 1000000000 * C * ‖dyn c n‖ := by positivity
      have hm := mul_le_mul_of_nonneg_left hc2 hfac
      linarith
    exact h1.trans hR

/-! ### 2. Residual Positive-Gain Bundle & New Planar Zero-Area Criteria -/

/-- On `c ∈ residual ∧ ¬Ample c`, positive-gain returns simultaneously force the explicit
`ProductFlat.scaled` (`LocalCubic.Target.Flat`), explicit `WideFlat.scaled` (`Rotor.Return`),
and Pass 34's `ProductFlat.alternative` (where `critical i c ≠ critical j c` holds
automatically from injectivity of the critical orbit on `residual`). -/
public theorem residual_positive_gain_flat_and_rotor_bundle_of_not_ample
    {δ A B ε D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) (hD : 0 < D) (hq : 0 < q) :
    ∃ C_f C_s C_w : ℝ, 1 ≤ C_f ∧ 1 ≤ C_s ∧ 1 ≤ C_w ∧
      ∀ {c : ℂ}, c ∈ residual → ¬Ample c →
        ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
          (ShortLift.Short c n q A C_f ∨
            ∃ i j, i < j ∧ j < n ∧ q * (j - i) ≤ n ∧
              critical i c ≠ critical j c ∧
              ShortLift.Near c n i C_f ∧ ShortLift.Near c n j C_f ∧
              B * ‖mulAt c (critical i c) (j - i) - 1‖ < 1) ∧
          (ShortLift.Short c n q A C_s ∨
            ∃ k : ℕ, 0 < k ∧ q * k ≤ n ∧ ∀ r : ℝ,
              32 * B * C_s * ‖dyn c n‖ ≤ r →
              (∀ i, q * (i + 1) ≤ n → 16384 * B * r ≤ dist (critical i c) (critical n c)) →
              LocalCubic.Target.Flat c (critical n c) k r B) ∧
          (ShortLift.Short c n q A C_w ∨
            ∀ R : ℝ, 2000000000 * C_w * ‖dyn c n‖ ≤ R →
              LocalCubic.Target.Start c (critical n c) (n / q + 1) R →
              Return c (critical n c) (n / q + 1) R ε) := by
  obtain ⟨C_f, hCf, hAlt⟩ := ProductFlat.alternative hδ hA hB hq
  obtain ⟨C_s, hCs, hFS⟩ := product_flat_scaled_explicit_of_not_ample hδ hA hB hD hq
  obtain ⟨C_w, hCw, hWS⟩ := wide_flat_scaled_explicit_of_not_ample hδ hA hε hD hq
  refine ⟨C_f, C_s, C_w, hCf, hCs, hCw, fun {c} hres hnotA ↦ ?_⟩
  have hexc : c ∈ exceptional := exceptional_of_repelling hres.1 hres.2.1
  have hinj : Function.Injective (fun m ↦ critical m c) := hres.2.2.1
  filter_upwards [hAlt hexc hnotA hD, hFS hexc hnotA, hWS hexc hnotA] with n h1 h2 h3
  intro hDyn hGain
  refine ⟨?_, h2 hDyn hGain, h3 hDyn hGain⟩
  rcases h1 hDyn hGain with hSh | ⟨i, j, hij, hjn, hqji, hni, hnj, hmul⟩
  · exact Or.inl hSh
  · exact Or.inr ⟨i, j, hij, hjn, hqji, fun heq ↦ (ne_of_lt hij) (hinj heq), hni, hnj, hmul⟩

/-- Planar zero-area criterion for violating explicit `ProductFlat.scaled`
(`LocalCubic.Target.Flat`) at positive-gain returns. -/
public theorem infiniteReturns_product_flat_scaled_violation_null
    {δ A B D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : 0 < A) (hB : 1 ≤ B) (hD : 0 < D) (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n ∧
          ¬ShortLift.Short c n q A C ∧
          ∀ k : ℕ, 0 < k → q * k ≤ n → ∃ r : ℝ,
            32 * B * C * ‖dyn c n‖ ≤ r ∧
            (∀ i, q * (i + 1) ≤ n → 16384 * B * r ≤ dist (critical i c) (critical n c)) ∧
            ¬LocalCubic.Target.Flat c (critical n c) k r B} = 0 := by
  obtain ⟨C, hC, hFS⟩ := product_flat_scaled_explicit_of_not_ample hδ hA hB hD hq
  refine ⟨C, hC, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hns, hnf⟩, hEv⟩ :=
    (hc.2.and_eventually (hFS hc.1.exceptional_mem hna)).exists
  rcases hEv hDyn hGain with hSh | ⟨k, hk, hqk, hFlat⟩
  · exact hns hSh
  · obtain ⟨r, hr, hsep, hnot⟩ := hnf k hk hqk
    exact hnot (hFlat r hr hsep)

/-- Planar zero-area criterion for violating explicit `WideFlat.scaled`
(`Gap.Rotor.Start → Gap.Rotor.Return`) at positive-gain returns. -/
public theorem infiniteReturns_wide_flat_rotor_violation_null
    {δ A ε D : ℝ} {q : ℕ}
    (hδ : 0 < δ) (hA : 0 < A) (hε : 0 < ε) (hD : 0 < D) (hq : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧
      volume {c : ℂ | InfiniteReturns c ∧
        ∃ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D ∧ δ ≤ Contacts.gain c n ∧
          ¬ShortLift.Short c n q A C ∧
          ∃ R : ℝ, 2000000000 * C * ‖dyn c n‖ ≤ R ∧
            LocalCubic.Target.Start c (critical n c) (n / q + 1) R ∧
            ¬Return c (critical n c) (n / q + 1) R ε} = 0 := by
  obtain ⟨C, hC, hWS⟩ := wide_flat_scaled_explicit_of_not_ample hδ hA hε hD hq
  refine ⟨C, hC, measure_mono_null (fun c hc ↦ ?_) ample_null⟩
  refine ⟨hc.1.exceptional_mem.1, ?_⟩
  by_contra hna
  obtain ⟨n, ⟨hDyn, hGain, hns, R, hR, hSt, hnr⟩, hEv⟩ :=
    (hc.2.and_eventually (hWS hc.1.exceptional_mem hna)).exists
  rcases hEv hDyn hGain with hSh | hRot
  · exact hns hSh
  · exact hnr (hRot R hR hSt)

/-- Exact Pass 35 master equivalence upgrading Pass 34 with explicit `ProductFlat.scaled`
(`LocalCubic.Target.Flat`) and `WideFlat.scaled` (`Gap.Rotor.Return`) obstructions. -/
public theorem infiniteReturns_null_iff_master_pass35_obstruction :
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
        (∀ (δ A B ε D : ℝ) (q : ℕ),
          0 < δ → 0 < A → 1 ≤ B → 0 < ε → 0 < D → 0 < q →
          ∃ C_f C_s C_w : ℝ, 1 ≤ C_f ∧ 1 ≤ C_s ∧ 1 ≤ C_w ∧
            ∀ᶠ n : ℕ in atTop, ‖dyn c (n + 1)‖ ≤ D → δ ≤ Contacts.gain c n →
              (ShortLift.Short c n q A C_f ∨
                ∃ i j, i < j ∧ j < n ∧ q * (j - i) ≤ n ∧
                  critical i c ≠ critical j c ∧
                  ShortLift.Near c n i C_f ∧ ShortLift.Near c n j C_f ∧
                  B * ‖mulAt c (critical i c) (j - i) - 1‖ < 1) ∧
              (ShortLift.Short c n q A C_s ∨
                ∃ k : ℕ, 0 < k ∧ q * k ≤ n ∧ ∀ r : ℝ,
                  32 * B * C_s * ‖dyn c n‖ ≤ r →
                  (∀ i, q * (i + 1) ≤ n → 16384 * B * r ≤ dist (critical i c) (critical n c)) →
                  LocalCubic.Target.Flat c (critical n c) k r B) ∧
              (ShortLift.Short c n q A C_w ∨
                ∀ R : ℝ, 2000000000 * C_w * ‖dyn c n‖ ≤ R →
                  LocalCubic.Target.Start c (critical n c) (n / q + 1) R →
                  Return c (critical n c) (n / q + 1) R ε))} = 0 := by
  constructor
  · intro h0
    exact measure_mono_null (fun c hc ↦ hc.1) h0
  · intro hnull
    rw [infiniteReturns_null_iff_master_pass34_obstruction]
    refine measure_mono_null (fun c hc ↦ ?_) hnull
    rcases hc with ⟨hinf, hres, hamp, hnr, hY, hCub, hIdx, _⟩
    refine ⟨hinf, hres, hamp, hnr, hY, hCub, hIdx, ?_⟩
    intro δ A B ε D q hδ hA hB hε hD hq
    obtain ⟨C_f, C_s, C_w, hCf, hCs, hCw, hBun⟩ :=
      residual_positive_gain_flat_and_rotor_bundle_of_not_ample hδ hA hB hε hD hq
    exact ⟨C_f, C_s, C_w, hCf, hCs, hCw, hBun hres hamp⟩

end
end MandelbrotArea.Periods
