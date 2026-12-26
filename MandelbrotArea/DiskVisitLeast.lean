module

public import MandelbrotArea.DiskVisitBasic

/-!
# Selecting a first significant gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {D : ℂ → Set ℂ} {M N : Set ℂ} {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ}
  {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}

public theorem gapsWithin_first (k : M.Finite) (w : (gapsWithin f p cL α β).Nonempty) :
    ∃ u ∈ gapsWithin f p cL α β, gapsWithin f p cL α u.1 = ∅ := by
  obtain ⟨u,h,b⟩ := Set.exists_min_image _ Prod.snd (gapsWithin_finite k) w
  refine ⟨u,h,Set.eq_empty_of_forall_notMem ?_⟩
  intro v g
  have lt := g.2.2.trans_lt (activeGaps.lt h.1)
  exact lt.not_ge (b v ⟨g.1,g.2.1,lt.le.trans h.2.2⟩)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
