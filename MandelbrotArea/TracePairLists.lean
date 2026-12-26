module

public import MandelbrotArea.TracePairBasic

/-!
# A component absent from both visit lists misses both short rails
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {P G : ℂ → ℂ} {T Z : Set ℂ} {u v α β : ℝ}

public theorem FirstOn.misses_start (e : Z ∈ B.lifted P)
    (m : Z ∉ (E.met B P G α u \ {T}) ∪ (E.met B P G β v \ {T})) (a₀ : Z ≠ T) :
    Disjoint Z (E.shortRails G α β u v) := by
  apply disjoint_left.mpr
  rintro _ z (⟨t,h,rfl⟩ | ⟨t,h,rfl⟩)
  · exact m (.inl ⟨⟨e,t,Ico_subset_Icc_self h,z⟩,a₀⟩)
  · exact m (.inr ⟨⟨e,t,Ico_subset_Icc_self h,z⟩,a₀⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
