module

public import MandelbrotArea.DiskGapBasic

/-!
# The endpoints of a physical gap are on the disk rims
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {M : Set ℂ} {D : ℂ → Set ℂ} {L : ℝ → ℂ} {α β : ℝ}

public theorem DiskGap.ends (g : DiskGap M D L α β a b) (d : DiskLayer M D)
    (c : ContinuousOn L (Icc 0 1)) : L α ∈ frontier (D a) ∧ L β ∈ frontier (D b) := by
  have outside (z : ℂ) (v : z ∈ M) :
      MapsTo (g.arc c) (Icc 0 1) (interior (D z))ᶜ := by
    have clear : MapsTo (g.arc c) (Ioo 0 1) (D z)ᶜ := fun _ w => g.away c w v
    simpa only [closure_Ioo zero_ne_one, closure_compl] using
      clear.closure (g.arc c).continuous
  rw [frontier, (d.pointed a g.left.mark).compact.isClosed.closure_eq,
    frontier, (d.pointed b g.right.mark).compact.isClosed.closure_eq]
  refine ⟨⟨g.left.point, ?_⟩, ⟨g.right.point, ?_⟩⟩
  · rw [← g.arc_zero c]
    exact outside a g.left.mark (left_mem_Icc.mpr zero_le_one)
  · rw [← g.arc_one c]
    exact outside b g.right.mark (right_mem_Icc.mpr zero_le_one)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
