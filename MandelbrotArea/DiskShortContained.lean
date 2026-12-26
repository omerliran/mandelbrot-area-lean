module

public import MandelbrotArea.DiskShortBasic

/-!
# A gap confined to its starting collar returns to the same disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M N U : Set ℂ} {D : ℂ → Set ℂ} {L : ℝ → ℂ} {α β : ℝ}
  {a b : ℂ} {C : ℂ → ℂ} {χ : ℂ → ℂ → ℂ}

public theorem DiskGap.in_collar (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N)
    (d : DiskCollar M D a U C) (w : ∀ t ∈ Icc α β, L t ∈ U) :
    b = a ∧ ∀ t, g.path c f p t ∈ U := by
  have e : b = a := by
    by_contra ne
    exact disjoint_left.mp (d.disjoint b g.right.mark ne) (w β ⟨g.lt.le, le_rfl⟩) g.right.point
  subst b
  have cap := (g.join c f p).change (Subset.refl M) d.contains d.contains
  exact ⟨rfl, cap.inside (fun t => w _ (leafTime_closed g.lt.le t))⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
