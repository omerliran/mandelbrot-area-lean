module

public import MandelbrotArea.DiskVisitBasic

/-!
# Gaps inside a connector are peripheral and return to their starting marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ}
  {a y z : ℂ} {α β α₁ β₁ : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)}

public theorem Connector.peripheral (u : Connector f p cL α β a)
    (v : α ≤ α₁) (w : β₁ ≤ β) (g : DiskGap M D L α₁ β₁ y z) :
    Peripheral M (g.path cL f p) := by
  by_contra e
  have hit : (α₁, β₁) ∈ gapsWithin f p cL α β := ⟨g.active e, v, w⟩
  rw [u.quiet] at hit
  exact hit

public theorem Connector.same_mark (u : Connector f p cL α β a)
    (v : α ≤ α₁) (w : β₁ ≤ β) (g : DiskGap M D L α₁ β₁ y z) : y = z := by
  by_contra ne
  exact g.of_ne cL f p ne (u.peripheral v w g)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
