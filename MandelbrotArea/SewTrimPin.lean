module

public import MandelbrotArea.SewTrimBasic

/-!
# A span between retained endpoints fills the original gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {γ : C(I,ℂ)}

public theorem DiskGap.pin (g : DiskGap K D L α β a b)
    (i : K ⊆ M) (u : Connector f p cL α α₁ a) (v : Connector f p cL β₁ β b)
    (d : ActiveSpan f p cL i α₁ β₁ a b γ) :
    Same K (g.path cL f (i.trans p)) γ := by
  have l : α = α₁ := le_antisymm u.le (le_of_not_gt fun h ↦
    g.clear α₁ ⟨h,d.lt.trans_le v.le⟩ a g.left.mark u.right.point)
  have r : β₁ = β := le_antisymm v.le (le_of_not_gt fun h ↦
    g.clear β₁ ⟨u.le.trans_lt d.lt,h⟩ b g.right.mark v.left.point)
  subst α₁ β₁
  exact d.at_gap g

end MandelbrotArea.Periods.Renorm.Coverage.Surface
