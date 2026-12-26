module

public import MandelbrotArea.FirstArrivalBasic

/-!
# Uniqueness of first contact and membership of the visited marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a a' b : ℂ} {D : ℂ → Set ℂ} {M N : Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β β' : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω ω' : List C(I,ℂ)}

public theorem Arrival.unique_time (h : Arrival f p cL α a β b ω)
    (g : Arrival f p cL α a' β' b ω') : β = β' := by
  exact le_antisymm
    (le_of_not_gt fun t => h.miss ⟨g.lt.le,t⟩ g.word.ends.2.1.point)
    (le_of_not_gt fun t => g.miss ⟨h.lt.le,t⟩ h.word.ends.2.1.point)

public theorem Arrival.marked (h : Arrival f p cL α a β b ω) :
    (↑(reachedMarks ω b) : Set ℂ) ⊆ M := by
  rw [reachedMarks, Finset.coe_insert]
  exact insert_subset h.word.ends.2.1.mark h.word.sources

end MandelbrotArea.Periods.Renorm.Coverage.Surface
