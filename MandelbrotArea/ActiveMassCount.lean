module

public import MandelbrotArea.ActiveMassBasic

/-!
# Pointwise domination of the active sheet count
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {ι : Type} [Fintype ι] {Ω : ι → Set ℂ} {U₀ : Set ℂ} {c : ℕ}

public theorem sheetCount_le (s₀ : ∀ j, Ω j ⊆ U₀)
    (b₀ : ∀ z ∈ U₀, Fintype.card {j // z ∈ Ω j} ≤ c) (z : ℂ) :
    sheetCount Ω z ≤ U₀.indicator (fun _ => (c:ℝ)) z := by
  by_cases hz : z ∈ U₀
  · rw [indicator_of_mem hz]
    have bound := b₀ z hz
    rw [Fintype.card_subtype] at bound
    simp only [sheetCount, indicator_apply, Finset.sum_boole]
    exact Nat.cast_le.mpr bound
  · have miss (j : ι) : z ∉ Ω j := fun h ↦ hz (s₀ j h)
    simp [sheetCount, miss, hz]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
