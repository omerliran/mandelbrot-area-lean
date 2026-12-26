module

public import MandelbrotArea.DiskLayerBasic

/-!
# One common signed layer for the raw and pushed pullbacks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {D J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}

public theorem signed_link (t : ∀ b ∈ M, DiskPair x P (D b) b (J b) (u b)) :
    DiskLink x P M D (signedLayer x P J u) := by
  have signs (b z : ℂ) :
      (∃ a, (P ∘ quad x) a = b ∧ z ∈ signDisk (J b) (u b) a) ↔
      ∃ a, (P ∘ quad x) a = b ∧ z ∈ signedLayer x P J u a := by
    constructor <;> rintro ⟨a, rfl, h⟩ <;> exact ⟨a, rfl, h⟩
  exact ⟨fun a ha => (t _ ha).choose rfl,
    fun b hb z => ((t b hb).cover z).trans (signs b z),
    fun b hb z => ((t b hb).pushed z).trans (signs b z)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
