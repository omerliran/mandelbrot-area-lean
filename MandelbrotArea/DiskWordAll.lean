module

public import MandelbrotArea.DiskWordBasic

/-!
# Every significant gap in the interval occurs in its physical word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ}
  {a b y z : ℂ} {α β α₁ β₁ : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

public theorem PhysicalWord.includes (v : PhysicalWord f p cL α a β b ω)
    (g : DiskGap M D L α₁ β₁ y z) (e : g.essential cL f p)
    (l : α ≤ α₁) (r : β₁ ≤ β) : g.path cL f p ∈ ω := by
  induction v with
  | nil u => exact (e (u.peripheral l r g)).elim
  | cons u d _ _ ih =>
    rcases g.compare (f.layer.mono p) d with early | late | ⟨rfl, rfl, rfl, rfl⟩
    · exact (e (u.peripheral l early g)).elim
    · exact List.mem_cons.mpr (Or.inr (ih late r))
    · exact List.mem_cons.mpr (Or.inl rfl)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
