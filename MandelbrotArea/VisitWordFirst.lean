module

public import MandelbrotArea.VisitWordBasic

/-!
# First contact with a visited lifted component
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {P : ℂ → ℂ}
  {U Y : Set ℂ} {t : ℝ} {L : ℝ → ℂ}

public theorem PuncturedLayout.first_time (q₀ : PuncturedLayout B U P)
    (c : ContinuousOn L (Icc 0 t)) (g : MapsTo L (Icc 0 t) disk)
    (y₀ : Y ∈ B.lifted P) (h₀ : ∃ v ∈ Icc (0:ℝ) t, L v ∈ Y) :
    ∃ v ∈ Icc (0:ℝ) t, L v ∈ Y ∧ ∀ u ∈ Ico 0 v, L u ∉ Y := by
  obtain ⟨r,i,h⟩ := h₀
  obtain ⟨v,⟨j,m⟩,l⟩ := (q₀.times y₀ c g).exists_isLeast ⟨r,i,h⟩
  refine ⟨v,j,m,fun u e w => ?_⟩
  exact e.2.not_ge (l ⟨⟨e.1,e.2.le.trans j.2⟩,w⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
