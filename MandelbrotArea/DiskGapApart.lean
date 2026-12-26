module

public import MandelbrotArea.DiskGapBasic

/-!
# Consecutive contact gaps are disjoint in open time or agree
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b y z : ℂ} {M : Set ℂ} {D : ℂ → Set ℂ}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ}

public theorem DiskGap.compare (g : DiskGap M D L α β a b) (d : DiskLayer M D)
    (f : DiskGap M D L α₁ β₁ y z) :
    β ≤ α₁ ∨ β₁ ≤ α ∨ (α = α₁ ∧ β = β₁ ∧ a = y ∧ b = z) := by
  refine (le_or_gt β α₁).imp_right fun h => ?_
  refine (le_or_gt β₁ α).imp_right fun k => ?_
  have left : α = α₁ := le_antisymm
    (le_of_not_gt fun p => f.clear _ ⟨p,k⟩ _ g.left.mark g.left.point)
    (le_of_not_gt fun p => g.clear _ ⟨p,h⟩ _ f.left.mark f.left.point)
  have right : β = β₁ := le_antisymm
    (le_of_not_gt fun p => g.clear _ ⟨k,p⟩ _ f.right.mark f.right.point)
    (le_of_not_gt fun p => f.clear _ ⟨h,p⟩ _ g.right.mark g.right.point)
  subst α₁ β₁
  exact ⟨rfl, rfl, d.unique g.left.mark f.left.mark g.left.point f.left.point,
    d.unique g.right.mark f.right.mark g.right.point f.right.point⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
