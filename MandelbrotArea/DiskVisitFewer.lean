module

public import MandelbrotArea.DiskVisitBasic

/-!
# Advancing past an active gap decreases the number of remaining gaps
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ}
  {α β α₁ β₁ : ℝ} {u₁ : ℝ × ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)}

public theorem gapsWithin_subset (v : α ≤ α₁) (w : β₁ ≤ β) :
    gapsWithin f p cL α₁ β₁ ⊆ gapsWithin f p cL α β :=
  fun _ t => ⟨t.1, v.trans t.2.1, t.2.2.trans w⟩

public theorem gapsWithin_fewer (k : M.Finite) (h : u₁ ∈ gapsWithin f p cL α β) :
    (gapsWithin f p cL u₁.2 β).ncard < (gapsWithin f p cL α β).ncard := by
  have lt := activeGaps.lt h.1
  exact ncard_lt_ncard
    ⟨gapsWithin_subset (h.2.1.trans lt.le) le_rfl, fun sub => lt.not_ge (sub h).2.1⟩
    (gapsWithin_finite k)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
