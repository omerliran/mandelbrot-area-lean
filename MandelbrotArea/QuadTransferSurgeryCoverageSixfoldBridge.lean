module

public import MandelbrotArea.QuadTransferTreeArithmeticTraceTailBridge
public import MandelbrotArea.SurgeryStripCoverage
public import MandelbrotArea.SurgeryTwiceCoverage
public import MandelbrotArea.SurgeryTwoScaleCoverage
public import MandelbrotArea.SurgeryWholeProductCoverage
public import MandelbrotArea.SurgeryWindowsCoverage
public import MandelbrotArea.SurgeryYoungerCoverage

/-!
# Pass 106: Sixfold `Surgery*Coverage` Nullity & `coreExceptional` Obstructions (Strip, Twice, TwoScale, WholeProduct, Windows, Younger)

Bridges all six prebuilt `Surgery*Coverage` modules (`SurgeryStripCoverage`,
`SurgeryTwiceCoverage`, `SurgeryTwoScaleCoverage`, `SurgeryWholeProductCoverage`,
`SurgeryWindowsCoverage`, `SurgeryYoungerCoverage`) onto `Renorm.InfiniteReturns` and
`coreExceptional`:

1. `infiniteReturns_surgery_strip_and_twoScale_null`: zero-area elimination inside
   `InfiniteReturns` (with `c ∉ attracting`) of both `Surgery.Strip.coverage` and
   `Surgery.TwoScale.coverage` loci.
2. `infiniteReturns_surgery_twice_and_windows_null`: zero-area elimination inside
   `InfiniteReturns ∩ exceptional` (with `c ∉ attracting`) of both `Surgery.Twice.coverage`
   and `Surgery.Windows.coverage` loci.
3. `infiniteReturns_surgery_wholeProduct_and_younger_null`: zero-area elimination inside
   `InfiniteReturns ∩ exceptional` of both `Surgery.WholeProduct.coverage` and
   `Surgery.Younger.coverage` loci.
4. `coreExceptional_surgery_strip_and_twoScale_obstructions`: pointwise `Strip.obstruction`
   and `TwoScale.obstruction` cost/burden lower bounds on `coreExceptional`.
5. `coreExceptional_surgery_twice_and_windows_old_component_forcing`: pointwise `Twice.old`
   and `Windows.old` old-component forcing on `coreExceptional`.
6. `coreExceptional_surgery_wholeProduct_and_younger_obstructions`: pointwise
   `WholeProduct.obstruction` and `Younger.obstruction` on `coreExceptional`.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology Real ENNReal BigOperators

namespace MandelbrotArea.Periods.QuadTransferSurgeryCoverageSixfoldBridge
noncomputable section

open MandelbrotArea.Periods
open MandelbrotArea.Periods.Renorm
open MandelbrotArea.Periods.Renorm.Visits.Punctures
open MandelbrotArea.Periods.Renorm.Visits
open MandelbrotArea.Periods.Surgery
open MandelbrotArea.Periods.Surgery.Crowd
open MandelbrotArea.Periods.Surgery.Circuit
open MandelbrotArea.Periods.Surgery.Blocks
open MandelbrotArea.Periods.Surgery.Windows
open MandelbrotArea.Periods.Renorm.Visits.Punctures.Contacts
open MandelbrotArea.Periods.Susceptibility
open MandelbrotArea.Rigidity
open MandelbrotArea.Schottky

/-- **Zero-area elimination of `Surgery.Strip` and `Surgery.TwoScale` coverage loci inside `InfiniteReturns`:** -/
public theorem infiniteReturns_surgery_strip_and_twoScale_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∉ attracting ∧
      ((∃ C B : ℝ, 1 ≤ C ∧ ∃ᶠ n in atTop, Low c C n ∧ ∃ (H : ↑components) (R T : ℝ),
          Cluster.Nearest c n H ∧ 1 ≤ T ∧ R ≤ 2 * dist c (central H).val ∧
          R ≤ T * (R - dist c (central H).val) ∧ 0 < R ∧
          Strip.cost c n C R T ≤ times n H * (B + Real.log (times n H))) ∨
       (∃ B : ℝ, 1 ≤ B ∧ ∃ᶠ n in atTop, ∃ (H : ↑components) (R T : ℝ),
          Cluster.Nearest c n H ∧ 0 < R ∧ 1 ≤ T ∧ R ≤ 2 * dist c (central H).val ∧
          R ≤ T * (R - dist c (central H).val) ∧
          T ^ 3 * Prefix.burden c n 1 R ≤ B * (times n H) ^ 2))} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, hna, hdisj⟩
  refine ⟨hinf, ?_⟩
  rcases hdisj with ⟨C, B, hC, hstrip⟩ | ⟨B, hB, htwo⟩
  · exact Strip.coverage hna hC hstrip
  · exact TwoScale.coverage hna hB htwo

/-- **Zero-area elimination of `Surgery.Twice` and `Surgery.Windows` coverage loci inside `InfiniteReturns ∩ exceptional`:** -/
public theorem infiniteReturns_surgery_twice_and_windows_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ exceptional ∧ c ∉ attracting ∧
      ((∃ (A δ : ℝ) (q : ℕ), 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
          ∃ᶠ n in atTop, Low c A n ∧ ∃ H : ↑components, Cluster.Nearest c n H ∧
            ∃ I : Finset ↑components, I.card ≤ q ∧ Covers c n ((1 + δ) * dist c (central H).val) I ∧
            ∀ G ∈ I, 2 * period G < n → ∃ i, period G ≤ i ∧ i ≤ 2 * period G ∧ Low c A i) ∨
       (∃ (A δ : ℝ) (q : ℕ), 1 ≤ A ∧ 0 < δ ∧ δ ≤ 1 ∧
          ∃ᶠ n in atTop, Low c A n ∧ ∃ H : ↑components, Cluster.Nearest c n H ∧
            Young c n ((1 + δ) * dist c (central H).val) ∧
            ∃ I : Finset ↑components, I.card ≤ q ∧
              Covers c n ((1 + δ) * dist c (central H).val) I))} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, hexc, hna, hdisj⟩
  refine ⟨hinf, ?_⟩
  rcases hdisj with ⟨A, δ, q, hA, hδ0, hδ1, htw⟩ | ⟨A, δ, q, hA, hδ0, hδ1, hwin⟩
  · exact Twice.coverage hna hA hδ0 hδ1 q htw
  · exact Windows.coverage hexc hA hδ0 hδ1 q hwin

/-- **Zero-area elimination of `Surgery.WholeProduct` and `Surgery.Younger` coverage loci inside `InfiniteReturns ∩ exceptional`:** -/
public theorem infiniteReturns_surgery_wholeProduct_and_younger_null :
    volume {c : ℂ | Renorm.InfiniteReturns c ∧ c ∈ exceptional ∧
      ((∃ δ A B : ℝ, 0 < δ ∧ 0 < A ∧ 0 < B ∧
          ∃ᶠ n in atTop, ‖dyn c (n + 1)‖ ≤ B ∧ δ ≤ Contacts.gain c n ∧
            WholeProduct.Test c n A) ∨
       (∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧
          ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
            Cluster.Nearest c p H ∧ m < p ∧ Low c A m ∧ Low c A (p + m) ∧
            Younger.Only c H δ m))} = 0 := by
  refine measure_mono_null ?_ infiniteReturns_ample_null
  rintro c ⟨hinf, hexc, hdisj⟩
  refine ⟨hinf, ?_⟩
  rcases hdisj with ⟨δ, A, B, hδ, hA, hB, hwp⟩ | ⟨A, δ, hA, hδ, hy⟩
  · exact WholeProduct.coverage hexc hδ hA hB hwp
  · exact Younger.coverage hexc hA hδ hy

/-- **Pointwise `Surgery.Strip` and `Surgery.TwoScale` cost/burden lower bounds on `coreExceptional`:** -/
public theorem coreExceptional_surgery_strip_and_twoScale_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) (hna : c ∉ attracting) :
    (∀ {C : ℝ}, 1 ≤ C → ∀ B : ℝ, ∀ᶠ n in atTop, Low c C n →
      ∀ (H : ↑components) (R T : ℝ), Cluster.Nearest c n H →
        1 ≤ T → R ≤ 2 * dist c (central H).val → R ≤ T * (R - dist c (central H).val) → 0 < R →
        times n H * (B + Real.log (times n H)) < Strip.cost c n C R T) ∧
    (∀ {B : ℝ}, 1 ≤ B → ∀ᶠ n in atTop, ∀ (H : ↑components) (R T : ℝ), Cluster.Nearest c n H →
      0 < R → 1 ≤ T → R ≤ 2 * dist c (central H).val →
      R ≤ T * (R - dist c (central H).val) →
      B * (times n H) ^ 2 < T ^ 3 * Prefix.burden c n 1 R) :=
  ⟨fun hC B => Strip.obstruction hna hC hc.2.2.2.2.2.2 B,
   fun hB => TwoScale.obstruction hna hB hc.2.2.2.2.2.2⟩

/-- **Pointwise `Surgery.Twice` and `Surgery.Windows` old-component forcing on `coreExceptional`:** -/
public theorem coreExceptional_surgery_twice_and_windows_old_component_forcing
    {c : ℂ} (hc : c ∈ coreExceptional) (hna : c ∉ attracting) :
    (∀ {A δ : ℝ}, 0 < A → 0 < δ → δ ≤ 1 → ∀ q : ℕ, ∀ᶠ n in atTop, Low c A n →
      ∀ H : ↑components, Cluster.Nearest c n H →
        ∀ I : Finset ↑components, I.card ≤ q → Covers c n ((1 + δ) * dist c (central H).val) I →
        ∃ G : ↑components, 2 * period G < n ∧
          dist c (central G).val < (1 + δ) * dist c (central H).val ∧
          ∀ i, period G ≤ i → i ≤ 2 * period G → ¬ Low c A i) ∧
    (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ → δ ≤ 1 → ∀ q : ℕ, ∀ᶠ n in atTop, Low c A n →
      ∀ H : ↑components, Cluster.Nearest c n H →
        ∀ I : Finset ↑components, I.card ≤ q → Covers c n ((1 + δ) * dist c (central H).val) I →
        ∃ G : ↑components, 2 * period G ≤ n ∧
          dist c (central G).val < (1 + δ) * dist c (central H).val) :=
  ⟨fun hA hδ0 hδ1 q => Twice.old hna hc.2.2.2.2.2.2 hA hδ0 hδ1 q,
   fun hA hδ0 hδ1 q => Windows.old hc.1 hc.2.2.2.2.2.2 hA hδ0 hδ1 q⟩

/-- **Pointwise `Surgery.WholeProduct` and `Surgery.Younger` obstructions on `coreExceptional`:** -/
public theorem coreExceptional_surgery_wholeProduct_and_younger_obstructions
    {c : ℂ} (hc : c ∈ coreExceptional) :
    (∀ {δ A B : ℝ}, 0 < δ → 0 < A → 0 < B → ∀ᶠ n in atTop,
      ‖dyn c (n + 1)‖ ≤ B → δ ≤ Contacts.gain c n →
      ∃ i j, i + j < n ∧ ∀ y ∈ zeros c n,
        A * (‖critical j c‖ ^ 2 * ‖dyn c i‖) < dist y c * ‖dyn c n‖) ∧
    (∀ {A δ : ℝ}, 1 ≤ A → 0 < δ → ∀ᶠ p in atTop,
      ∀ (H : ↑components) (m : ℕ), period H = p → Cluster.Nearest c p H →
        m < p → Low c A m → Low c A (p + m) → ¬ Younger.Only c H δ m) :=
  ⟨fun hδ hA hB => WholeProduct.obstruction hc.1 hc.2.2.2.2.2.2 hδ hA hB,
   fun hA hδ => Younger.obstruction hc.1 hc.2.2.2.2.2.2 hA hδ⟩

end
end MandelbrotArea.Periods.QuadTransferSurgeryCoverageSixfoldBridge
