module

public import MandelbrotArea.CodeLeafBasic

/-!
# Combining the exit tests at distinct crossing centers
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {q : ℕ} {M : Set ℂ} {D : ℂ → Set ℂ} {θ : ℝ} {F : Set (ℝ → ℂ)}

public theorem StripCost.at_centers {V : Finset ℂ}
    (v : q ≤ V.card) (u : DiskLayer M D)
    (t : ∀ a ∈ V, ∃ W, StripCost W θ ∧ ∀ L ∈ F,
      ∃ s t b, DiskGap M D L s t a b ∧ Tested W L (Ioo s t)) :
    ∃ W, StripCost W (q*θ) ∧ ∀ L ∈ F, TestCount W L q := by
  obtain ⟨centers⟩ : Nonempty (Fin q ↪ ↥V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using v)
  choose W cost test using fun i => t (centers i) (centers i).property
  obtain ⟨bound, le⟩ := StripCost.sum cost
  refine ⟨fun z => ∑ i, W i z, by simpa using bound, ?_⟩
  intro L h
  refine testCount_of_gaps (Subtype.val_injective.comp centers.injective) u ?_
  intro i
  obtain ⟨s, r, b, gap, tested⟩ := test i L h
  exact ⟨s, r, b, gap, tested.increase (le i)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
